#!/usr/bin/env python3
"""Sub-second mechanical repository gates for Laminar.

Reads only local repository files, emits structured repair diagnostics for AI
agents, and enforces that every gate declares what it does NOT see.
"""

from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
import os
from pathlib import Path
import re
import sys
import time
from typing import Callable, Iterable
import unittest

IGNORED_DIRS = {
    ".git",
    "papers",
    "target",
    "__pycache__",
    ".pytest_cache",
    ".ruff_cache",
    ".mypy_cache",
}
IGNORED_SUFFIXES = {".pyc", ".pyo", ".pyd", ".swp"}
IGNORED_NAMES = {".DS_Store"}
KNOWN_TOP_DIRS = {".githooks", "scripts", "specs", "docs", "crates", "src", "tests"}

PAPERS_DIR_NAME = "papers"
PDF_EXT = "pdf"
PAPERS_PATH_RE = re.compile(r"(?<![A-Za-z0-9_])" + PAPERS_DIR_NAME + r"/")
PDF_FILE_RE = re.compile(r"\b[\w.-]+\." + PDF_EXT + r"\b", re.IGNORECASE)

MD_LINK_RE = re.compile(r"!?\[[^\]]*\]\(([^)]+)\)")
INLINE_CODE_RE = re.compile(r"`([^`]+)`")
ROOT_FILE_RE = re.compile(
    r"^(?:[A-Z][A-Z0-9_-]*\.[a-z][a-z0-9]{0,5}|\.gitignore|Makefile|Cargo\.toml|pyproject\.toml)$"
)
DIR_REF_RE = re.compile(r"^(?:\.[a-z0-9_-]+|[a-z][a-z0-9_-]*)/(?:[A-Za-z0-9_.-]+/)*$")
FILE_EXT_RE = re.compile(r"\.[a-z][a-z0-9]{0,5}$")
DOI_PREFIX_RE = re.compile(r"^10\.\d{4,9}/")
LINE_ANCHOR_RE = re.compile(r"^L(\d+)(?:-L?(\d+))?$")

Violation = tuple[str, str, str]  # (location, violation, repair)


@dataclass(frozen=True)
class GateSpec:
    gate_id: str
    summary: str
    fn: Callable[[Path], list[Violation]]
    does_not_see: str


@dataclass(frozen=True)
class Diagnostic:
    gate_id: str
    location: str
    violation: str
    repair: str
    blind_spot: str

    def format_block(self) -> str:
        return (
            f"FAIL [{self.gate_id}] {self.location}\n"
            f"  violation:  {self.violation}\n"
            f"  repair:     {self.repair}\n"
            f"  blind_spot: {self.blind_spot}"
        )


def iter_repo_files(root: Path) -> Iterable[Path]:
    stack = [root]
    files: list[Path] = []
    while stack:
        current = stack.pop()
        for entry in current.iterdir():
            if entry.name in IGNORED_NAMES or entry.name.endswith("~"):
                continue
            if entry.is_dir():
                if entry.name not in IGNORED_DIRS:
                    stack.append(entry)
            elif entry.is_file():
                if entry.suffix not in IGNORED_SUFFIXES:
                    files.append(entry)
    files.sort()
    return files


def iter_non_fenced_lines(path: Path) -> Iterable[tuple[int, str]]:
    fence_marker: str | None = None
    for lineno, raw_line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        stripped = raw_line.lstrip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            marker = stripped[:3]
            if fence_marker is None:
                fence_marker = marker
                continue
            if fence_marker == marker:
                fence_marker = None
                continue
        if fence_marker is None:
            yield lineno, raw_line


def rel(root: Path, path: Path, lineno: int | None = None) -> str:
    rel_path = path.relative_to(root).as_posix()
    return f"{rel_path}:{lineno}" if lineno is not None else rel_path


def gate_clean_boundaries(root: Path) -> list[Violation]:
    errors: list[Violation] = []
    gitignore = root / ".gitignore"
    if not gitignore.is_file():
        errors.append((
            ".gitignore",
            "Missing `.gitignore` at repository root.",
            f"Create `.gitignore` and add `{PAPERS_DIR_NAME}/` on its own line.",
        ))
    else:
        entries = {
            line.strip().lstrip("/")
            for line in gitignore.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.lstrip().startswith("#")
        }
        if f"{PAPERS_DIR_NAME}/" not in entries and PAPERS_DIR_NAME not in entries:
            errors.append((
                ".gitignore",
                f"`.gitignore` does not exclude `{PAPERS_DIR_NAME}/`.",
                f"Add `{PAPERS_DIR_NAME}/` to `.gitignore` and ensure local papers stay untracked.",
            ))

    origin_file = root / "origin.md"
    if origin_file.exists():
        errors.append((
            "origin.md",
            "Bootstrap file `origin.md` is still present at repository root.",
            "Distill any remaining notes into English documentation (`CHARTER.md`) and remove `origin.md`.",
        ))

    pre_commit = root / ".githooks" / "pre-commit"
    if not pre_commit.is_file() or not os.access(pre_commit, os.X_OK):
        errors.append((
            ".githooks/pre-commit",
            "Missing or non-executable `.githooks/pre-commit` hook.",
            "Create `.githooks/pre-commit` invoking `./gate` and mark it executable (`chmod +x .githooks/pre-commit`).",
        ))

    git_config = root / ".git" / "config"
    if git_config.is_file():
        cfg_text = git_config.read_text(encoding="utf-8", errors="replace")
        if not re.search(r"^\s*hooksPath\s*=\s*\.githooks\s*$", cfg_text, re.MULTILINE):
            errors.append((
                ".git/config",
                "Git `core.hooksPath` is not configured to `.githooks`; commits would bypass mechanical gates.",
                "Run `git config core.hooksPath .githooks` in the repository root.",
            ))

    git_index = root / ".git" / "index"
    if git_index.is_file():
        raw_index = git_index.read_bytes()
        if (PAPERS_DIR_NAME + "/").encode("ascii") in raw_index:
            errors.append((
                ".git/index",
                f"Files under `{PAPERS_DIR_NAME}/` are staged or tracked in `.git/index`.",
                f"Run `git rm --cached -r {PAPERS_DIR_NAME}/` so local papers are never committed.",
            ))

    for file_path in iter_repo_files(root):
        if file_path.name == ".gitignore":
            continue
        try:
            lines = file_path.read_text(encoding="utf-8").splitlines()
        except UnicodeDecodeError:
            errors.append((
                rel(root, file_path),
                "Non-UTF-8 or binary file found in tracked workspace.",
                f"Remove binary artifact `{rel(root, file_path)}` or ignore its directory in `.gitignore`.",
            ))
            continue

        for lineno, line in enumerate(lines, start=1):
            if PAPERS_PATH_RE.search(line) or PDF_FILE_RE.search(line):
                errors.append((
                    rel(root, file_path, lineno),
                    "Forbidden local paper path or PDF filename reference detected.",
                    "Cite literature academically by author, title, venue, and year instead of file paths.",
                ))
    return errors


def gate_map_budget(root: Path) -> list[Violation]:
    errors: list[Violation] = []
    agents_md = root / "AGENTS.md"
    if not agents_md.is_file():
        return [(
            "AGENTS.md",
            "Missing `AGENTS.md` agent map at repository root.",
            "Create `AGENTS.md` (<= 65 lines) with `## Map`, `## Commands`, `## Session Protocol`, and `## Traps`.",
        )]

    all_lines = agents_md.read_text(encoding="utf-8").splitlines()
    if len(all_lines) > 65:
        errors.append((
            "AGENTS.md",
            f"`AGENTS.md` is {len(all_lines)} lines, exceeding the 65-line single-page attention budget.",
            "Tighten prose in `AGENTS.md` or graduate mechanizable traps into `scripts/gate.py`.",
        ))

    required_sections = ["## Map", "## Commands", "## Session Protocol", "## Traps"]
    found_positions: dict[str, int] = {}
    current_section: str | None = None
    trap_ids: list[str] = []
    trap_re = re.compile(r"^- \*\*(T\d{2})\*\*: \S+")

    for lineno, line in iter_non_fenced_lines(agents_md):
        stripped = line.strip()
        if stripped.startswith("## "):
            current_section = stripped
            if stripped in required_sections and stripped not in found_positions:
                found_positions[stripped] = lineno
            continue
        if current_section == "## Traps" and stripped.startswith("- "):
            m = trap_re.match(stripped)
            if not m:
                errors.append((
                    rel(root, agents_md, lineno),
                    f"Malformed trap entry `{stripped}` under `## Traps`.",
                    "Format every trap bullet as `- **TNN**: <concise unmechanized lesson>`.",
                ))
            else:
                tid = m.group(1)
                if tid in trap_ids:
                    errors.append((
                        rel(root, agents_md, lineno),
                        f"Duplicate trap identifier `{tid}` in `AGENTS.md`.",
                        "Assign each trap in `AGENTS.md` a unique `TNN` identifier.",
                    ))
                trap_ids.append(tid)

    missing = [sec for sec in required_sections if sec not in found_positions]
    if missing:
        errors.append((
            "AGENTS.md",
            f"`AGENTS.md` is missing required section(s): {', '.join(missing)}.",
            f"Include all required headings in order: {', '.join(required_sections)}.",
        ))
    else:
        ordered = [found_positions[sec] for sec in required_sections]
        if ordered != sorted(ordered):
            errors.append((
                "AGENTS.md",
                "`AGENTS.md` sections are out of canonical order.",
                f"Order sections as: {', '.join(required_sections)}.",
            ))

    if len(trap_ids) > 12:
        errors.append((
            "AGENTS.md",
            f"`AGENTS.md` lists {len(trap_ids)} traps, exceeding the 12-trap cap.",
            "Convert mechanizable traps into checks in `scripts/gate.py` and delete them from `AGENTS.md`.",
        ))
    return errors


def _validate_target_path(
    root: Path,
    base_dir: Path,
    raw_path: str,
    line_bounds: tuple[int, int] | None,
    source_loc: str,
    line_count_cache: dict[Path, int],
) -> Violation | None:
    resolved_root = root.resolve()
    candidate = (base_dir / raw_path).resolve()
    try:
        rel_candidate = candidate.relative_to(resolved_root)
    except ValueError:
        return (
            source_loc,
            f"Referenced path `{raw_path}` escapes repository root.",
            "Use a repository-relative path pointing inside the workspace.",
        )

    if rel_candidate.parts and rel_candidate.parts[0] == PAPERS_DIR_NAME:
        return (
            source_loc,
            f"Referenced path `{raw_path}` targets gitignored `{PAPERS_DIR_NAME}/`.",
            "Remove the file-path reference and cite the publication academically instead.",
        )

    if not candidate.exists():
        return (
            source_loc,
            f"Referenced path `{raw_path}` does not exist in repository.",
            f"Create `{rel_candidate.as_posix()}` or update the stale path reference at `{source_loc}`.",
        )

    if raw_path.endswith("/") and not candidate.is_dir():
        return (
            source_loc,
            f"Directory-style reference `{raw_path}` points to a non-directory.",
            f"Remove trailing `/` or create directory `{rel_candidate.as_posix()}/`.",
        )

    if line_bounds is not None and candidate.is_file():
        start_line, end_line = line_bounds
        if candidate not in line_count_cache:
            line_count_cache[candidate] = len(candidate.read_text(encoding="utf-8").splitlines())
        total = line_count_cache[candidate]
        if start_line < 1 or end_line < start_line or end_line > total:
            return (
                source_loc,
                f"Line reference `{raw_path}` ({start_line}..{end_line}) is out of range (file has {total} lines).",
                f"Update the line anchor at `{source_loc}` to fall within `1..{total}`.",
            )
    return None


def _extract_inline_candidate(token: str) -> list[tuple[str, tuple[int, int] | None]]:
    tok = token.strip()
    if not tok:
        return []

    if tok.startswith("./") or " ./" in tok:
        results: list[tuple[str, tuple[int, int] | None]] = []
        for part in re.split(r"\s*(?:&&|\|\||;)\s*", tok):
            words = part.strip().split()
            if words and words[0].startswith("./") and len(words[0]) > 2:
                results.append((words[0][2:], None))
        return results

    force_check = False
    prefixed = re.match(r"^(?:spec|test):([A-Za-z0-9_./:-]+)$", tok)
    if prefixed:
        tok = prefixed.group(1)
        force_check = True

    if (
        any(ch in tok for ch in " \t*?<>|{}();=[]\"'~^$\\")
        or "..." in tok
        or "NNN" in tok
        or "MMM" in tok
        or DOI_PREFIX_RE.match(tok)
    ):
        return []

    line_bounds: tuple[int, int] | None = None
    loc_match = re.match(r"^([^:]+):(\d+)(?::\d+)?$", tok)
    if loc_match:
        path_part = loc_match.group(1)
        ln = int(loc_match.group(2))
        line_bounds = (ln, ln)
    else:
        if ":" in tok:
            return []
        path_part = tok

    if force_check:
        return [(path_part, line_bounds)]
    if ROOT_FILE_RE.match(path_part) or DIR_REF_RE.match(path_part):
        return [(path_part, line_bounds)]
    if "/" in path_part:
        segments = path_part.split("/")
        if any(seg == "" for seg in segments):
            return []
        first, last = segments[0], segments[-1]
        if first in KNOWN_TOP_DIRS or FILE_EXT_RE.search(last):
            return [(path_part, line_bounds)]
    return []


def gate_prose_references(root: Path) -> list[Violation]:
    errors: list[Violation] = []
    line_count_cache: dict[Path, int] = {}

    for md_path in iter_repo_files(root):
        if md_path.suffix != ".md":
            continue
        for lineno, line in iter_non_fenced_lines(md_path):
            if line.strip().startswith("- **owns**:"):
                continue
            source_loc = rel(root, md_path, lineno)
            for match in MD_LINK_RE.finditer(line):
                raw_target = match.group(1).strip().split()[0]
                if raw_target.startswith(("http://", "https://", "mailto:", "#")):
                    continue
                if raw_target.startswith("file://"):
                    errors.append((
                        source_loc,
                        f"Non-portable `file://` URI `{raw_target}` in repository Markdown.",
                        "Replace `file://` URI with a repository-relative Markdown link.",
                    ))
                    continue
                path_part, _, anchor = raw_target.partition("#")
                bounds: tuple[int, int] | None = None
                if anchor:
                    m_anchor = LINE_ANCHOR_RE.match(anchor)
                    if m_anchor:
                        start = int(m_anchor.group(1))
                        end = int(m_anchor.group(2) or start)
                        bounds = (start, end)
                err = _validate_target_path(
                    root, md_path.parent, path_part, bounds, source_loc, line_count_cache
                )
                if err is not None:
                    errors.append(err)

            scrubbed = MD_LINK_RE.sub(" ", line)
            for match in INLINE_CODE_RE.finditer(scrubbed):
                for path_part, bounds in _extract_inline_candidate(match.group(1)):
                    err = _validate_target_path(
                        root, root, path_part, bounds, source_loc, line_count_cache
                    )
                    if err is not None:
                        errors.append(err)
    return errors


def _parse_field_bullets(lines: list[tuple[int, str]]) -> dict[str, tuple[int, str]]:
    fields: dict[str, tuple[int, str]] = {}
    bullet_re = re.compile(r"^- \*\*([a-z_]+)\*\*:\s*(.*)$")
    for lineno, line in lines:
        m = bullet_re.match(line.strip())
        if m:
            fields[m.group(1)] = (lineno, m.group(2).strip())
    return fields


def _parse_board_cards(
    root: Path, board_md: Path
) -> tuple[
    list[Violation],
    list[tuple[str, str, int, str, list[tuple[int, str]]]],
    set[str],
    set[str],
]:
    errors: list[Violation] = []
    required_board_secs = ["## Escalations", "## Active", "## Ready"]
    sec_positions: dict[str, int] = {}
    current_sec: str | None = None
    current_card: tuple[str, str, int, str, list[tuple[int, str]]] | None = None
    cards: list[tuple[str, str, int, str, list[tuple[int, str]]]] = []
    done_cards: set[str] = set()
    seen_cards: set[str] = set()
    done_bullets = 0
    card_heading_re = re.compile(r"^### (C-\d{3}):\s*(\S.*)$")
    done_id_re = re.compile(r"^- `(C-\d{3})`:")

    for lineno, line in iter_non_fenced_lines(board_md):
        stripped = line.strip()
        if stripped.startswith("## "):
            if current_card is not None:
                cards.append(current_card)
                current_card = None
            current_sec = stripped
            if stripped in required_board_secs and stripped not in sec_positions:
                sec_positions[stripped] = lineno
            continue

        if current_sec in ("## Active", "## Ready") and stripped.startswith("### "):
            if current_card is not None:
                cards.append(current_card)
            m = card_heading_re.match(stripped)
            if not m:
                errors.append((
                    rel(root, board_md, lineno),
                    f"Malformed card heading `{stripped}`.",
                    "Format every card heading as `### C-NNN: <concise title>`.",
                ))
                current_card = None
            else:
                current_card = (m.group(1), m.group(2).strip(), lineno, current_sec, [])
            continue

        if current_card is not None:
            current_card[4].append((lineno, line))
        elif current_sec in ("## Done", "## Done (Recent)") and stripped.startswith("- "):
            done_bullets += 1
            m_done = done_id_re.match(stripped)
            if not m_done:
                errors.append((
                    rel(root, board_md, lineno),
                    f"Malformed `{current_sec}` entry `{stripped}`.",
                    "Format completed summary bullets as ``- `C-NNN`: <one-line outcome>``.",
                ))
            else:
                cid = m_done.group(1)
                if cid in seen_cards:
                    errors.append((
                        rel(root, board_md, lineno),
                        f"Duplicate card ID `{cid}` in `BOARD.md`.",
                        "Assign every card a unique `C-NNN` identifier.",
                    ))
                seen_cards.add(cid)
                done_cards.add(cid)

    if current_card is not None:
        cards.append(current_card)

    missing_secs = [s for s in required_board_secs if s not in sec_positions]
    if missing_secs:
        errors.append((
            "BOARD.md",
            f"`BOARD.md` is missing required section(s): {', '.join(missing_secs)}.",
            f"Include sections in order: {', '.join(required_board_secs)}.",
        ))
    elif [sec_positions[s] for s in required_board_secs] != sorted(
        sec_positions[s] for s in required_board_secs
    ):
        errors.append((
            "BOARD.md",
            "`BOARD.md` sections are out of order.",
            f"Order sections as: {', '.join(required_board_secs)}.",
        ))

    if done_bullets > 50:
        errors.append((
            "BOARD.md",
            f"`## Done` has {done_bullets} entries (max 50).",
            "Archive ancient `Done` entries once no active or ready card depends on them.",
        ))

    return errors, cards, done_cards, seen_cards


def _parse_depends_on(raw: str) -> list[str] | None:
    cleaned = raw.strip().strip("`")
    if cleaned == "none":
        return []
    parts = [p.strip().strip("`") for p in raw.split(",")]
    if not parts or any(not re.match(r"^C-\d{3}$", p) for p in parts):
        return None
    return parts


def _parse_owns(raw: str) -> list[str] | None:
    parts = [p.strip().strip("`") for p in raw.split(",")]
    if not parts:
        return None
    for p in parts:
        if (
            not p
            or p.startswith(("/", "./"))
            or ".." in p.split("/")
            or p.split("/")[0] == PAPERS_DIR_NAME
            or not re.match(r"^[A-Za-z0-9_./-]+$", p)
        ):
            return None
    return parts


VALID_EFFORTS: tuple[str, ...] = ("light", "standard", "deep", "spike")
EFFORT_DISPLAY_ORDER: tuple[str, ...] = ("spike", "deep", "standard", "light")
DEEP_SEAM_PREFIXES: tuple[str, ...] = (
    "specs/",
    "crates/laminar-verify/",
    "crates/laminar-lpvm/src/verify.rs",
    "crates/laminar-pipeline/src/bridge.rs",
)


def _paths_overlap(p1: str, p2: str) -> bool:
    a = p1.rstrip("/")
    b = p2.rstrip("/")
    return a == b or a.startswith(b + "/") or b.startswith(a + "/")


def compute_ready_frontier(root: Path) -> list[tuple[str, str, str, list[str], list[str]]]:
    board_md = root / "BOARD.md"
    if not board_md.is_file():
        return []
    _, cards, done_cards, _ = _parse_board_cards(root, board_md)
    frontier: list[tuple[str, str, str, list[str], list[str]]] = []
    for cid, title, _, sec, body in cards:
        if sec != "## Ready":
            continue
        fields = _parse_field_bullets(body)
        if "depends_on" not in fields or "effort" not in fields:
            continue
        effort = fields["effort"][1].strip().strip("`")
        if effort not in VALID_EFFORTS:
            continue
        deps = _parse_depends_on(fields["depends_on"][1])
        owns = _parse_owns(fields["owns"][1]) if "owns" in fields else []
        if deps is not None and all(d in done_cards for d in deps):
            frontier.append((cid, title, effort, deps, owns or []))
    return frontier


def gate_work_and_faults(root: Path) -> list[Violation]:
    errors: list[Violation] = []
    board_md = root / "BOARD.md"
    bugs_md = root / "BUGS.md"

    active_cards = 0

    if not board_md.is_file():
        errors.append((
            "BOARD.md",
            "Missing `BOARD.md` Kanban queue.",
            "Create `BOARD.md` with `## Escalations`, `## Active`, and `## Ready` sections.",
        ))
    else:
        b_errs, cards, done_cards, seen_cards = _parse_board_cards(root, board_md)
        errors.extend(b_errs)
        dep_graph: dict[str, list[str]] = {}
        owns_map: dict[str, list[str]] = {}
        card_lines: dict[str, int] = {}
        ready_card_ids: list[str] = []
        active_card_ids: list[str] = []

        for cid, _, clineno, sec, body in cards:
            if cid in seen_cards:
                errors.append((
                    rel(root, board_md, clineno),
                    f"Duplicate card ID `{cid}` in `BOARD.md`.",
                    "Give each card a unique `C-NNN` identifier.",
                ))
            seen_cards.add(cid)
            card_lines[cid] = clineno
            if sec == "## Active":
                active_cards += 1
                active_card_ids.append(cid)
            elif sec == "## Ready":
                ready_card_ids.append(cid)
            fields = _parse_field_bullets(body)
            for req_field in ("depends_on", "owns", "effort", "because", "postcondition", "verify"):
                if req_field not in fields or not fields[req_field][1]:
                    errors.append((
                        rel(root, board_md, clineno),
                        f"Card `{cid}` is missing non-empty `- **{req_field}**:` field.",
                        f"Add `- **{req_field}**: <value>` under `### {cid}`.",
                    ))
            if "depends_on" in fields and fields["depends_on"][1]:
                dep_line, dep_raw = fields["depends_on"]
                deps = _parse_depends_on(dep_raw)
                if deps is None:
                    errors.append((
                        rel(root, board_md, dep_line),
                        f"Card `{cid}` has malformed `depends_on` value `{dep_raw}`.",
                        "Set `- **depends_on**:` to `none` or comma-separated `C-NNN` IDs.",
                    ))
                else:
                    dep_graph[cid] = deps
            if "owns" in fields and fields["owns"][1]:
                own_line, own_raw = fields["owns"]
                owns = _parse_owns(own_raw)
                if owns is None:
                    errors.append((
                        rel(root, board_md, own_line),
                        f"Card `{cid}` has malformed `owns` value `{own_raw}`.",
                        "Set `- **owns**:` to comma-separated repo-relative file or directory prefixes.",
                    ))
                else:
                    owns_map[cid] = owns
            card_effort: str | None = None
            if "effort" in fields and fields["effort"][1]:
                eff_line, eff_raw = fields["effort"]
                cleaned_eff = eff_raw.strip().strip("`")
                if cleaned_eff not in VALID_EFFORTS:
                    errors.append((
                        rel(root, board_md, eff_line),
                        f"Card `{cid}` has invalid `effort` value `{eff_raw}`.",
                        "Set `- **effort**:` to `light`, `standard`, `deep`, or `spike` (`DEC-008`).",
                    ))
                else:
                    card_effort = cleaned_eff
            if card_effort == "light" and cid in owns_map:
                eff_line = fields["effort"][0]
                for own_p in owns_map[cid]:
                    for deep_p in DEEP_SEAM_PREFIXES:
                        if _paths_overlap(own_p, deep_p):
                            errors.append((
                                rel(root, board_md, eff_line),
                                f"Card `{cid}` has `effort: light` but its `owns` (`{own_p}`) overlaps formal/kernel seam `{deep_p}`.",
                                "Either split mechanical test/surface work into a narrower `owns` path disjoint from kernel seams, or raise `- **effort**:` to `deep` (or `spike`) per `DEC-008`.",
                            ))
                            break

        for cid, deps in dep_graph.items():
            unknown = [d for d in deps if d not in seen_cards]
            if unknown:
                errors.append((
                    rel(root, board_md, card_lines[cid]),
                    f"Card `{cid}` depends on unknown card(s): {', '.join(unknown)}.",
                    "Reference only existing `C-NNN` cards in `BOARD.md`.",
                ))
            if cid in active_card_ids:
                unmet = [d for d in deps if d not in done_cards]
                if unmet:
                    errors.append((
                        rel(root, board_md, card_lines[cid]),
                        f"Active card `{cid}` has unmet dependency(ies): {', '.join(unmet)}.",
                        "Move only causally unblocked cards (`./gate --ready`) into `## Active`.",
                    ))

        state: dict[str, int] = {}
        reported_cycle = False

        def visit(node: str) -> None:
            nonlocal reported_cycle
            state[node] = 1
            for nxt in dep_graph.get(node, []):
                st = state.get(nxt, 0)
                if st == 1 and not reported_cycle:
                    reported_cycle = True
                    errors.append((
                        rel(root, board_md, card_lines.get(node, 1)),
                        f"Dependency cycle detected in `BOARD.md` involving `{node}` -> `{nxt}`.",
                        "Break the `depends_on` cycle so `BOARD.md` forms a strict DAG.",
                    ))
                elif st == 0 and nxt in dep_graph:
                    visit(nxt)
            state[node] = 2

        for cid in dep_graph:
            if state.get(cid, 0) == 0:
                visit(cid)

        unblocked_ready = [
            cid
            for cid in ready_card_ids
            if cid in dep_graph and cid in owns_map and all(d in done_cards for d in dep_graph[cid])
        ]
        for idx, c1 in enumerate(unblocked_ready):
            for c2 in unblocked_ready[idx + 1:]:
                conflicts = [
                    (p1, p2)
                    for p1 in owns_map[c1]
                    for p2 in owns_map[c2]
                    if _paths_overlap(p1, p2)
                ]
                if conflicts:
                    p1, p2 = conflicts[0]
                    errors.append((
                        rel(root, board_md, card_lines[c2]),
                        f"Parallel-ready cards `{c1}` (`{p1}`) and `{c2}` (`{p2}`) have overlapping `owns` write sets.",
                        f"(1) Partition `- **owns**:` into disjoint crate/file prefixes; OR (2) add a `depends_on` edge between `{c1}` and `{c2}`.",
                    ))

    active_bugs = 0
    seen_bugs: set[str] = set()

    if not bugs_md.is_file():
        errors.append((
            "BUGS.md",
            "Missing `BUGS.md` fault address registry.",
            "Create `BUGS.md` with a `## Faults` section.",
        ))
    else:
        has_faults_sec = False
        in_faults = False
        current_bug: tuple[str, int, list[tuple[int, str]]] | None = None
        bugs: list[tuple[str, int, list[tuple[int, str]]]] = []
        bug_heading_re = re.compile(r"^### (BUG-\d{3}):\s*(\S.*)$")

        for lineno, line in iter_non_fenced_lines(bugs_md):
            stripped = line.strip()
            if stripped.startswith("## "):
                if current_bug is not None:
                    bugs.append(current_bug)
                    current_bug = None
                in_faults = stripped == "## Faults"
                if in_faults:
                    has_faults_sec = True
                continue
            if in_faults and stripped.startswith("### "):
                if current_bug is not None:
                    bugs.append(current_bug)
                m = bug_heading_re.match(stripped)
                if not m:
                    errors.append((
                        rel(root, bugs_md, lineno),
                        f"Malformed fault heading `{stripped}` under `## Faults`.",
                        "Format every fault heading as `### BUG-NNN: <short summary>`.",
                    ))
                    current_bug = None
                else:
                    current_bug = (m.group(1), lineno, [])
                continue
            if current_bug is not None:
                current_bug[2].append((lineno, line))

        if current_bug is not None:
            bugs.append(current_bug)

        if not has_faults_sec:
            errors.append((
                "BUGS.md",
                "`BUGS.md` is missing `## Faults` section.",
                "Add `## Faults` to `BUGS.md`.",
            ))

        for bid, blineno, body in bugs:
            if bid in seen_bugs:
                errors.append((
                    rel(root, bugs_md, blineno),
                    f"Duplicate fault ID `{bid}` in `BUGS.md`.",
                    "Assign each fault a unique permanent `BUG-NNN` identifier.",
                ))
            seen_bugs.add(bid)
            fields = _parse_field_bullets(body)
            for req in ("status", "symptom", "repro", "root_cause", "regression_test"):
                if req not in fields or not fields[req][1]:
                    errors.append((
                        rel(root, bugs_md, blineno),
                        f"Fault `{bid}` is missing non-empty `- **{req}**:` field.",
                        f"Add `- **{req}**: <value>` under `### {bid}`.",
                    ))
            if "status" in fields:
                st_line, st_val = fields["status"]
                if st_val not in {"open", "active", "fixed"}:
                    errors.append((
                        rel(root, bugs_md, st_line),
                        f"Fault `{bid}` has invalid status `{st_val}`.",
                        "Set `- **status**:` to `open`, `active`, or `fixed`.",
                    ))
                elif st_val == "active":
                    active_bugs += 1
                elif st_val == "fixed":
                    rc = fields.get("root_cause", (blineno, ""))[1].lower()
                    if rc.startswith(("pending", "tbd", "todo", "unknown")) or not rc:
                        errors.append((
                            rel(root, bugs_md, blineno),
                            f"Fault `{bid}` is marked `fixed` without a concrete `root_cause`.",
                            "Record the diagnosed root cause before setting `- **status**: fixed`.",
                        ))
                    reg_raw = fields.get("regression_test", (blineno, ""))[1].strip("` ")
                    reg_path = (root / reg_raw).resolve()
                    try:
                        reg_path.relative_to(root.resolve())
                        in_repo = True
                    except ValueError:
                        in_repo = False
                    if not reg_raw or reg_raw.lower().startswith("pending") or not in_repo or not reg_path.is_file():
                        errors.append((
                            rel(root, bugs_md, blineno),
                            f"Fault `{bid}` is marked `fixed`, but `regression_test` (`{reg_raw}`) is not an existing file.",
                            "Point `- **regression_test**:` to the committed regression test file before marking `fixed`.",
                        ))

    total_wip = active_cards + active_bugs
    if total_wip > 1:
        errors.append((
            "BOARD.md",
            f"Single-piece-flow violation: {active_cards} active card(s) + {active_bugs} active fault(s) = WIP {total_wip} (> 1).",
            "Keep at most 1 item active across `BOARD.md` (`## Active`) and `BUGS.md` (`status: active`).",
        ))
    return errors


def _collect_known_ids(root: Path) -> tuple[set[str], set[str], set[str], set[str]]:
    traps: set[str] = set()
    cards: set[str] = set()
    bugs: set[str] = set()
    decs: set[str] = set()

    agents = root / "AGENTS.md"
    if agents.is_file():
        for _, line in iter_non_fenced_lines(agents):
            m = re.match(r"^- \*\*(T\d{2})\*\*:", line.strip())
            if m:
                traps.add(m.group(1))

    board = root / "BOARD.md"
    if board.is_file():
        for _, line in iter_non_fenced_lines(board):
            s = line.strip()
            for pat in (r"^### (C-\d{3}):", r"^- `(C-\d{3})`:"):
                m = re.match(pat, s)
                if m:
                    cards.add(m.group(1))

    bugs_file = root / "BUGS.md"
    if bugs_file.is_file():
        for _, line in iter_non_fenced_lines(bugs_file):
            m = re.match(r"^### (BUG-\d{3}):", line.strip())
            if m:
                bugs.add(m.group(1))

    dec_file = root / "DECISIONS.md"
    if dec_file.is_file():
        for _, line in iter_non_fenced_lines(dec_file):
            m = re.match(r"^## (DEC-\d{3}):", line.strip())
            if m:
                decs.add(m.group(1))

    return traps, cards, bugs, decs


def gate_memory_and_kaizen(root: Path) -> list[Violation]:
    errors: list[Violation] = []
    dec_md = root / "DECISIONS.md"
    journal_md = root / "JOURNAL.md"
    traps, cards, bugs, decs = _collect_known_ids(root)
    gate_prefixes = {g.gate_id.split("-")[0] for g in GATES}

    if not dec_md.is_file():
        errors.append((
            "DECISIONS.md",
            "Missing `DECISIONS.md` architectural decision log.",
            "Create `DECISIONS.md` with `## DEC-001: ...` entries.",
        ))
    else:
        dec_entries: list[tuple[str, int, list[tuple[int, str]]]] = []
        current_dec: tuple[str, int, list[tuple[int, str]]] | None = None
        seen_decs: set[str] = set()
        dec_re = re.compile(r"^## (DEC-\d{3}):\s*(\S.*)$")

        for lineno, line in iter_non_fenced_lines(dec_md):
            stripped = line.strip()
            if stripped.startswith("## "):
                if current_dec is not None:
                    dec_entries.append(current_dec)
                m = dec_re.match(stripped)
                if not m:
                    errors.append((
                        rel(root, dec_md, lineno),
                        f"Malformed decision heading `{stripped}`.",
                        "Format every decision heading as `## DEC-NNN: <title>`.",
                    ))
                    current_dec = None
                else:
                    current_dec = (m.group(1), lineno, [])
                continue
            if current_dec is not None:
                current_dec[2].append((lineno, line))

        if current_dec is not None:
            dec_entries.append(current_dec)

        if not dec_entries:
            errors.append((
                "DECISIONS.md",
                "`DECISIONS.md` contains no `DEC-NNN` entries.",
                "Record at least one foundational `## DEC-001: ...` decision.",
            ))

        for did, dlineno, body in dec_entries:
            if did in seen_decs:
                errors.append((
                    rel(root, dec_md, dlineno),
                    f"Duplicate decision ID `{did}` in `DECISIONS.md`.",
                    "Assign each decision a unique `DEC-NNN` identifier.",
                ))
            seen_decs.add(did)
            fields = _parse_field_bullets(body)
            for req in ("status", "context", "decision", "consequences"):
                if req not in fields or not fields[req][1]:
                    errors.append((
                        rel(root, dec_md, dlineno),
                        f"Decision `{did}` is missing non-empty `- **{req}**:` field.",
                        f"Add `- **{req}**: <value>` under `## {did}`.",
                    ))
            if "status" in fields:
                st_line, st_val = fields["status"]
                if st_val != "accepted":
                    m_sup = re.match(r"^superseded-by (DEC-\d{3})$", st_val)
                    if not m_sup:
                        errors.append((
                            rel(root, dec_md, st_line),
                            f"Invalid status `{st_val}` on `{did}`.",
                            "Use `accepted` or `superseded-by DEC-MMM`.",
                        ))
                    elif m_sup.group(1) == did or m_sup.group(1) not in decs:
                        errors.append((
                            rel(root, dec_md, st_line),
                            f"`{did}` references non-existent or self superseding decision `{m_sup.group(1)}`.",
                            "Point `superseded-by DEC-MMM` to an existing newer entry in `DECISIONS.md`.",
                        ))

    if not journal_md.is_file():
        errors.append((
            "JOURNAL.md",
            "Missing `JOURNAL.md` session Kaizen log.",
            "Create `JOURNAL.md` with newest-first `## YYYY-MM-DD — Session NNN: <summary>` entries.",
        ))
        return errors

    j_entries: list[tuple[int, int, list[tuple[int, str]]]] = []
    current_j: tuple[int, int, list[tuple[int, str]]] | None = None
    j_re = re.compile(r"^## \d{4}-\d{2}-\d{2} — Session (\d{3}):\s*(\S.*)$")

    for lineno, line in iter_non_fenced_lines(journal_md):
        stripped = line.strip()
        if stripped.startswith("## "):
            if current_j is not None:
                j_entries.append(current_j)
            m = j_re.match(stripped)
            if not m:
                errors.append((
                    rel(root, journal_md, lineno),
                    f"Malformed journal heading `{stripped}`.",
                    "Format session headings as `## YYYY-MM-DD — Session NNN: <summary>`.",
                ))
                current_j = None
            else:
                current_j = (int(m.group(1)), lineno, [])
            continue
        if current_j is not None:
            current_j[2].append((lineno, line))

    if current_j is not None:
        j_entries.append(current_j)

    if not j_entries:
        errors.append((
            "JOURNAL.md",
            "`JOURNAL.md` has no session entries.",
            "Record the initial session entry in `JOURNAL.md`.",
        ))
    elif len(j_entries) > 10:
        errors.append((
            "JOURNAL.md",
            f"`JOURNAL.md` has {len(j_entries)} entries, exceeding the 10-session rolling window.",
            "Archive older session entries after graduating durable lessons into gates, traps, or `DECISIONS.md`.",
        ))

    session_nums = [s for s, _, _ in j_entries]
    for prev_s, next_s in zip(session_nums, session_nums[1:]):
        if prev_s <= next_s:
            errors.append((
                "JOURNAL.md",
                "`JOURNAL.md` entries are not in strictly newest-first (`Session NNN` descending) order.",
                "Place the newest session entry at the top of `JOURNAL.md` with strictly increasing session numbers.",
            ))
            break

    artifact_re = re.compile(
        r"\b(?:(gate):(G\d{2})|(trap):(T\d{2})|(bug):(BUG-\d{3})|(card):(C-\d{3})|(dec):(DEC-\d{3})|(spec):(specs/[A-Za-z0-9_./-]+\.md)|(test):([A-Za-z0-9_./-]+))"
    )

    for sess_no, jlineno, body in j_entries:
        fields = _parse_field_bullets(body)
        for req in ("learned", "mistakes_and_mechanism", "next"):
            if req not in fields or not fields[req][1]:
                errors.append((
                    rel(root, journal_md, jlineno),
                    f"Session `{sess_no:03d}` is missing non-empty `- **{req}**:` Kaizen field.",
                    f"Add `- **{req}**: <reflection>` to Session `{sess_no:03d}` in `JOURNAL.md`.",
                ))

        for fname, (flineno, fval) in fields.items():
            matches = list(artifact_re.finditer(fval))
            if fname == "mistakes_and_mechanism":
                if not re.match(r"^none — \S.{10,}$", fval) and not matches:
                    errors.append((
                        rel(root, journal_md, flineno),
                        f"Session `{sess_no:03d}` `mistakes_and_mechanism` cites no concrete artifact mechanism.",
                        "Either write `none — <justification>` or cite an existing `gate:GNN`, `trap:TNN`, `bug:BUG-NNN`, `card:C-NNN`, `dec:DEC-NNN`, `spec:...`, or `test:...`.",
                    ))
            for m in matches:
                groups = [g for g in m.groups() if g is not None]
                kind, target = groups[0], groups[1]
                loc = rel(root, journal_md, flineno)
                if kind == "gate" and target not in gate_prefixes:
                    errors.append((loc, f"Unknown gate `{target}` cited in `JOURNAL.md`.", f"Use a registered gate prefix ({', '.join(sorted(gate_prefixes))})."))
                elif kind == "trap" and target not in traps:
                    errors.append((loc, f"Unknown trap `{target}` cited in `JOURNAL.md`.", "Cite an active `TNN` in `AGENTS.md` or update the citation if graduated to a `gate:GNN`."))
                elif kind == "bug" and target not in bugs:
                    errors.append((loc, f"Unknown fault `{target}` cited in `JOURNAL.md`.", "Register the fault in `BUGS.md` before citing it."))
                elif kind == "card" and target not in cards:
                    errors.append((loc, f"Unknown card `{target}` cited in `JOURNAL.md`.", "Cite an existing `C-NNN` card in `BOARD.md`."))
                elif kind == "dec" and target not in decs:
                    errors.append((loc, f"Unknown decision `{target}` cited in `JOURNAL.md`.", "Cite an existing `DEC-NNN` entry in `DECISIONS.md`."))
                elif kind in ("spec", "test") and not (root / target).is_file():
                    errors.append((loc, f"Cited `{kind}:{target}` does not exist on disk.", f"Create `{target}` or fix the `{kind}:` path in `JOURNAL.md`."))
    return errors


def gate_specs_and_blindspots(root: Path) -> list[Violation]:
    errors: list[Violation] = []
    specs_dir = root / "specs"
    required_spec_secs = [
        "## Purpose",
        "## Formalism & Design",
        "## Positive Examples",
        "## Negative Examples & Repair Diagnostics",
        "## Open Questions & Blind Spots",
    ]
    spec_name_re = re.compile(r"^(\d{3})-[a-z0-9-]+\.md$")

    if not specs_dir.is_dir():
        errors.append((
            "specs",
            "Missing `specs/` directory.",
            "Create `specs/` and add `specs/000-spec-standard.md`.",
        ))
    else:
        spec_files = sorted(p for p in specs_dir.iterdir() if p.is_file() and not p.name.startswith("."))
        if not spec_files:
            errors.append((
                "specs",
                "`specs/` contains no specification files.",
                "Add at least `specs/000-spec-standard.md` conforming to the 5-section spec template.",
            ))
        seen_nums: set[str] = set()
        for sp in spec_files:
            m = spec_name_re.match(sp.name)
            if not m:
                errors.append((
                    rel(root, sp),
                    f"Spec filename `{sp.name}` does not match `NNN-kebab-slug.md`.",
                    "Rename specification file to `specs/NNN-short-slug.md`.",
                ))
                continue
            num = m.group(1)
            if num in seen_nums:
                errors.append((
                    rel(root, sp),
                    f"Duplicate specification number `{num}` in `specs/`.",
                    "Assign each specification a unique 3-digit prefix `NNN`.",
                ))
            seen_nums.add(num)

            sec_pos: dict[str, int] = {}
            for lineno, line in iter_non_fenced_lines(sp):
                s = line.strip()
                if s in required_spec_secs and s not in sec_pos:
                    sec_pos[s] = lineno
            missing = [sec for sec in required_spec_secs if sec not in sec_pos]
            if missing:
                errors.append((
                    rel(root, sp),
                    f"Specification `{sp.name}` is missing section(s): {', '.join(missing)}.",
                    f"Include all five sections in order: {', '.join(required_spec_secs)}.",
                ))
            elif [sec_pos[s] for s in required_spec_secs] != sorted(sec_pos[s] for s in required_spec_secs):
                errors.append((
                    rel(root, sp),
                    f"Specification `{sp.name}` sections are out of canonical order.",
                    f"Order sections as: {', '.join(required_spec_secs)}.",
                ))

    gate_script = root / "scripts" / "gate.py"
    if not gate_script.is_file():
        errors.append((
            "scripts/gate.py",
            "Missing `scripts/gate.py` for blind-spot meta-audit.",
            "Keep gate definitions in `scripts/gate.py`.",
        ))
        return errors

    tree = ast.parse(gate_script.read_text(encoding="utf-8"), filename=str(gate_script))
    defined_gate_fns = {
        node.name: node.lineno
        for node in tree.body
        if isinstance(node, ast.FunctionDef) and node.name.startswith("gate_")
    }
    registered_fns = {g.fn.__name__: g for g in GATES}

    for fn_name, lineno in sorted(defined_gate_fns.items()):
        if fn_name not in registered_fns:
            errors.append((
                rel(root, gate_script, lineno),
                f"Gate function `{fn_name}` is defined in `scripts/gate.py` but missing from `GATES`.",
                f"Register `{fn_name}` in `GATES` with an explicit `does_not_see` blind-spot description.",
            ))

    seen_gate_ids: set[str] = set()
    for spec in GATES:
        if spec.gate_id in seen_gate_ids:
            errors.append((
                "scripts/gate.py",
                f"Duplicate gate ID `{spec.gate_id}` in `GATES`.",
                "Assign each `GateSpec` a unique `GNN-slug` identifier.",
            ))
        seen_gate_ids.add(spec.gate_id)
        if len(spec.does_not_see.strip()) < 25:
            errors.append((
                "scripts/gate.py",
                f"Gate `{spec.gate_id}` lacks a substantive `does_not_see` blind-spot note (>= 25 chars).",
                f"Document clearly on `{spec.gate_id}` what the mechanical check cannot observe.",
            ))
    return errors


GATES: tuple[GateSpec, ...] = (
    GateSpec(
        gate_id="G01-clean-boundaries",
        summary="Enforce gitignored local papers, active `.githooks`, zero file-path/PDF leaks, UTF-8 text, and no `origin.md`.",
        fn=gate_clean_boundaries,
        does_not_see="Cannot detect `--no-verify` hook bypasses, unattributed paraphrasing, or non-English prose free of banned path tokens.",
    ),
    GateSpec(
        gate_id="G02-map-budget",
        summary="Keep `AGENTS.md` within 65 lines with canonical sections and `<= 12` structured `TNN` traps.",
        fn=gate_map_budget,
        does_not_see="Cannot judge whether `AGENTS.md` omits a new subsystem or whether an active `TNN` trap is already mechanizable.",
    ),
    GateSpec(
        gate_id="G03-prose-references",
        summary="Verify every repository file path, `./` command, and `#L` line anchor mentioned in Markdown prose exists.",
        fn=gate_prose_references,
        does_not_see="Verifies path and line-range existence on disk, not semantic agreement between file contents and surrounding prose claims, nor paths inside fenced blocks.",
    ),
    GateSpec(
        gate_id="G04-work-and-faults",
        summary="Enforce Kanban DAG (`depends_on` acyclicity, readiness, disjoint parallel `owns`, and `effort` tiering), `WIP <= 1`, and fault proofs.",
        fn=gate_work_and_faults,
        does_not_see="Verifies disjoint `owns` and static `effort` seam rules (`DEC-008`), not rogue edits outside `owns` or emergent bugs whose tail duration exceeds an a priori tier.",
    ),
    GateSpec(
        gate_id="G05-memory-and-kaizen",
        summary="Validate `DECISIONS.md` lifecycle links and newest-first rolling `JOURNAL.md` (`<= 10` entries) with verified Kaizen artifact links.",
        fn=gate_memory_and_kaizen,
        does_not_see="Cannot detect `none — ...` rationalizations masking real mistakes or unrecorded architectural trade-offs.",
    ),
    GateSpec(
        gate_id="G06-specs-and-blindspots",
        summary="Enforce the 5-section positive/negative spec contract in `specs/` and AST-audit `scripts/gate.py` so every gate declares `does_not_see`.",
        fn=gate_specs_and_blindspots,
        does_not_see="Checks structural completeness of specs and gate blind-spot declarations, not mathematical soundness of inference or Horn rules.",
    ),
)


def run_all_gates(root: Path) -> tuple[list[Diagnostic], float]:
    start = time.perf_counter()
    diagnostics: list[Diagnostic] = []
    for gate in GATES:
        for loc, violation, repair in gate.fn(root):
            diagnostics.append(
                Diagnostic(
                    gate_id=gate.gate_id,
                    location=loc,
                    violation=violation,
                    repair=repair,
                    blind_spot=gate.does_not_see,
                )
            )
    elapsed_ms = (time.perf_counter() - start) * 1000.0
    if elapsed_ms >= 1000.0:
        diagnostics.append(
            Diagnostic(
                gate_id="G00-latency-budget",
                location="scripts/gate.py",
                violation=f"Gate suite took {elapsed_ms:.1f} ms, exceeding the 1000 ms sub-second budget.",
                repair="Optimize slow file scans in `scripts/gate.py` so repository gates stay well under 1 second.",
                blind_spot="Measures wall-clock runtime on the current host; cold disk caches or huge untracked trees can skew timing.",
            )
        )
    return diagnostics, elapsed_ms


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Laminar sub-second mechanical repository gates.")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent, help="Repository root.")
    parser.add_argument("--list", action="store_true", help="List all gates and what each gate does NOT see.")
    parser.add_argument("--ready", action="store_true", help="List causally unblocked cards in `BOARD.md` grouped by `effort` tier (`DEC-008`).")
    parser.add_argument(
        "--effort",
        choices=VALID_EFFORTS,
        default=None,
        help="Optional filter for `--ready` restricting output to a single `effort` tier (`DEC-008`).",
    )
    parser.add_argument("--self-test", action="store_true", help="Run positive and negative unit tests for the gate suite.")
    args = parser.parse_args(argv)

    if args.list:
        for g in GATES:
            print(f"[{g.gate_id}]")
            print(f"  checks:       {g.summary}")
            print(f"  does_not_see: {g.does_not_see}\n")
        return 0

    if args.ready:
        frontier = compute_ready_frontier(args.root.resolve())
        if args.effort is not None:
            frontier = [item for item in frontier if item[2] == args.effort]
        if not frontier:
            if args.effort is not None:
                print(f"No unblocked `{args.effort}` cards in `## Ready`.")
            else:
                print("No unblocked cards in `## Ready`.")
            return 0
        tier_note = f"filtered to effort={args.effort}" if args.effort is not None else "grouped by effort tier"
        print(f"Parallel-ready frontier ({len(frontier)} unblocked card(s), pairwise-disjoint owns, {tier_note}):")
        for tier in EFFORT_DISPLAY_ORDER:
            tier_cards = [item for item in frontier if item[2] == tier]
            if not tier_cards:
                continue
            print(f"  [{tier}]")
            for cid, title, effort, deps, owns in tier_cards:
                dep_str = ", ".join(deps) if deps else "none"
                own_str = ", ".join(owns)
                print(f"    {cid}: {title} [effort: {effort} | depends_on: {dep_str} | owns: {own_str}]")
        return 0

    if args.self_test:
        scripts_dir = Path(__file__).resolve().parent
        suite = unittest.defaultTestLoader.discover(start_dir=str(scripts_dir), pattern="test_*.py")
        runner = unittest.TextTestRunner(verbosity=2)
        result = runner.run(suite)
        return 0 if result.wasSuccessful() else 1

    diagnostics, elapsed_ms = run_all_gates(args.root.resolve())
    if diagnostics:
        for diag in diagnostics:
            print(diag.format_block())
            print()
        print(f"GATE FAILED: {len(diagnostics)} violation(s) across {len(GATES)} gates ({elapsed_ms:.1f} ms).")
        return 1

    print(f"OK: {len(GATES)} gates passed in {elapsed_ms:.1f} ms (run `./gate --list` to inspect blind spots).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
