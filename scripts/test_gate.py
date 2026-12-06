#!/usr/bin/env python3
"""Positive and negative unit tests for Laminar's sub-second mechanical gates."""

from __future__ import annotations

from pathlib import Path
import shutil
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from gate import compute_ready_frontier, run_all_gates  # noqa: E402


def copy_clean_workspace(dst: Path) -> None:
    for item in REPO_ROOT.iterdir():
        if item.name in {".git", "papers", "target", "__pycache__", ".pytest_cache"}:
            continue
        target = dst / item.name
        if item.is_dir():
            shutil.copytree(
                item,
                target,
                ignore=shutil.ignore_patterns("__pycache__", "*.pyc", ".pytest_cache"),
            )
        else:
            shutil.copy2(item, target)


class GateSuiteTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        copy_clean_workspace(self.root)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _gate_ids(self) -> set[str]:
        diags, elapsed_ms = run_all_gates(self.root)
        self.assertLess(elapsed_ms, 1000.0, "Gate suite must stay sub-second")
        return {d.gate_id for d in diags}

    def test_live_repository_passes_all_gates_subsecond(self) -> None:
        diags, elapsed_ms = run_all_gates(REPO_ROOT)
        self.assertEqual(diags, [], f"Unexpected diagnostics: {diags}")
        self.assertLess(elapsed_ms, 1000.0)

    def test_g01_catches_paper_path_and_pdf_leaks_and_origin(self) -> None:
        papers_ref = "papers" + "/flow.txt"
        pdf_ref = "some_paper." + "pd" + "f"
        charter = self.root / "CHARTER.md"
        charter.write_text(
            charter.read_text(encoding="utf-8") + f"\nSee {papers_ref} and {pdf_ref}.\n",
            encoding="utf-8",
        )
        (self.root / "origin.md").write_text("bootstrap\n", encoding="utf-8")
        (self.root / ".gitignore").write_text("/target/\n", encoding="utf-8")
        (self.root / ".git").mkdir()
        (self.root / ".git" / "config").write_text("[core]\n\trepositoryformatversion = 0\n", encoding="utf-8")

        diags, _ = run_all_gates(self.root)
        g01 = [d for d in diags if d.gate_id == "G01-clean-boundaries"]
        self.assertGreaterEqual(len(g01), 4)
        for d in g01:
            self.assertTrue(d.repair)
            self.assertTrue(d.blind_spot)

    def test_g02_enforces_agents_line_budget_and_trap_format(self) -> None:
        agents = self.root / "AGENTS.md"
        padded = agents.read_text(encoding="utf-8") + ("\n" * 40) + "- bad trap format\n"
        agents.write_text(padded, encoding="utf-8")

        ids = self._gate_ids()
        self.assertIn("G02-map-budget", ids)

    def test_g03_catches_phantom_paths_and_bad_anchors_but_allows_flow_types(self) -> None:
        doc = self.root / "docs" / "foundations.md"
        # Flow type `Handle/Handle` must pass cleanly without false positives:
        doc.write_text(
            doc.read_text(encoding="utf-8") + "\nValid lens type `Handle/Handle`.\n",
            encoding="utf-8",
        )
        self.assertEqual(self._gate_ids(), set())

        # Missing inline path and out-of-bounds anchor must fail:
        doc.write_text(
            doc.read_text(encoding="utf-8")
            + "\nBroken inline `specs/999-phantom.md` and [bad anchor](../CHARTER.md#L9999).\n",
            encoding="utf-8",
        )
        diags, _ = run_all_gates(self.root)
        g03 = [d for d in diags if d.gate_id == "G03-prose-references"]
        self.assertEqual(len(g03), 2)

    def test_g04_enforces_dag_single_piece_flow_and_fixed_bug_regression_proof(self) -> None:
        live_frontier = compute_ready_frontier(self.root)
        self.assertTrue(all(owns for _, _, _, _, owns in live_frontier))

        board = self.root / "BOARD.md"
        # Seed a self-contained DAG fixture so frontier assertions stay wave-independent:
        # keep all card IDs referenced in JOURNAL.md under `## Done` so G05 stays clean.
        existing_done: list[str] = []
        for ln in board.read_text(encoding="utf-8").splitlines():
            s = ln.strip()
            if s.startswith("- `C-"):
                existing_done.append(s)
            elif s.startswith("### C-"):
                cid = s.split(":", 1)[0].replace("### ", "").strip()
                existing_done.append(f"- `{cid}`: fixture stub.")
        board.write_text(
            "# Work Board\n\n"
            "## Escalations\n\n_None._\n\n"
            "## Active\n\n_Empty (WIP 0/1)._\n\n"
            "## Ready\n\n"
            "### C-090: Ready track A\n"
            "- **depends_on**: C-000\n"
            "- **owns**: crates/laminar-alpha/\n"
            "- **effort**: standard\n"
            "- **because**: x\n"
            "- **postcondition**: y\n"
            "- **verify**: `./gate`\n\n"
            "### C-091: Ready track B\n"
            "- **depends_on**: C-000\n"
            "- **owns**: crates/laminar-beta/\n"
            "- **effort**: light\n"
            "- **because**: x\n"
            "- **postcondition**: y\n"
            "- **verify**: `./gate`\n\n"
            "### C-092: Blocked downstream track\n"
            "- **depends_on**: C-090, C-091\n"
            "- **owns**: crates/laminar-alpha/\n"
            "- **effort**: deep\n"
            "- **because**: x\n"
            "- **postcondition**: y\n"
            "- **verify**: `./gate`\n\n"
            "## Done\n\n"
            + "\n".join(existing_done)
            + "\n",
            encoding="utf-8",
        )
        frontier = [(cid, eff) for cid, _, eff, _, _ in compute_ready_frontier(self.root)]
        self.assertEqual(frontier, [("C-090", "standard"), ("C-091", "light")])

        board.write_text(
            board.read_text(encoding="utf-8").replace(
                "## Active\n\n_Empty (WIP 0/1)._",
                "## Active\n\n### C-099: Active task\n- **depends_on**: C-000\n- **owns**: crates/laminar-extra/\n- **effort**: spike\n- **because**: needed\n- **postcondition**: done\n- **verify**: `./gate`",
            ),
            encoding="utf-8",
        )
        self.assertEqual(self._gate_ids(), set())

        # Pulling a blocked card to Active + introducing a cycle + overlapping parallel `owns` + invalid `effort` + `light` owning kernel seam + WIP > 1 + premature fixed bug must all fail:
        board.write_text(
            board.read_text(encoding="utf-8")
            .replace("- **depends_on**: C-000\n- **owns**: crates/laminar-extra/", "- **depends_on**: C-098\n- **owns**: crates/laminar-extra/")
            .replace(
                "## Ready\n",
                "## Ready\n\n### C-096: Light card touching kernel seam\n- **depends_on**: C-000\n- **owns**: crates/laminar-verify/src/\n- **effort**: light\n- **because**: x\n- **postcondition**: y\n- **verify**: `./gate`\n\n"
                "### C-097: Conflicting parallel card\n- **depends_on**: C-000\n- **owns**: crates/laminar-alpha/sub/\n- **effort**: medium\n- **because**: x\n- **postcondition**: y\n- **verify**: `./gate`\n\n"
                "### C-098: Cyclic task\n- **depends_on**: C-099\n- **owns**: crates/laminar-cyc/\n- **effort**: deep\n- **because**: x\n- **postcondition**: y\n- **verify**: `./gate`\n",
            ),
            encoding="utf-8",
        )
        bugs = self.root / "BUGS.md"
        bugs.write_text(
            bugs.read_text(encoding="utf-8")
            + "\n### BUG-091: Active bug\n"
            "- **status**: active\n"
            "- **symptom**: crash\n"
            "- **repro**: `./gate`\n"
            "- **root_cause**: pending\n"
            "- **regression_test**: pending\n\n"
            "### BUG-092: Prematurely closed bug\n"
            "- **status**: fixed\n"
            "- **symptom**: wrong type\n"
            "- **repro**: `./gate`\n"
            "- **root_cause**: pending\n"
            "- **regression_test**: pending\n",
            encoding="utf-8",
        )
        diags, _ = run_all_gates(self.root)
        g04 = [d for d in diags if d.gate_id == "G04-work-and-faults"]
        self.assertGreaterEqual(len(g04), 8)
        self.assertTrue(any("invalid `effort` value" in d.violation for d in g04))
        self.assertTrue(any("overlaps formal/kernel seam" in d.violation for d in g04))

    def test_g05_rejects_wishful_kaizen_and_dangling_artifact_links(self) -> None:
        journal = self.root / "JOURNAL.md"
        journal.write_text(
            "# Session Journal & Kaizen\n\n"
            "## 2026-12-06 — Session 002: Bad kaizen\n"
            "- **learned**: Something.\n"
            "- **mistakes_and_mechanism**: Be more careful next time.\n"
            "- **next**: Pull `card:C-999`.\n",
            encoding="utf-8",
        )
        diags, _ = run_all_gates(self.root)
        g05 = [d for d in diags if d.gate_id == "G05-memory-and-kaizen"]
        self.assertEqual(len(g05), 2)

    def test_g06_enforces_spec_sections_and_unregistered_gate_ast_audit(self) -> None:
        bad_spec = self.root / "specs" / "999-incomplete.md"
        bad_spec.write_text("# Spec 999\n\n## Purpose\nMissing negative examples.\n", encoding="utf-8")

        gate_py = self.root / "scripts" / "gate.py"
        gate_py.write_text(
            gate_py.read_text(encoding="utf-8")
            + "\n\ndef gate_unregistered(root: Path) -> list[Violation]:\n    return []\n",
            encoding="utf-8",
        )
        diags, _ = run_all_gates(self.root)
        g06 = [d for d in diags if d.gate_id == "G06-specs-and-blindspots"]
        self.assertEqual(len(g06), 2)


if __name__ == "__main__":
    unittest.main()
