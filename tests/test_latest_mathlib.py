"""Tests for scripts/maintenance/latest_mathlib.py (no network)."""

import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "maintenance"))

from latest_mathlib import newest, pinned, repin, version  # noqa: E402

LAKEFILE = (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")


def test_newest_skips_candidates_and_compares_numbers():
    assert newest(["v4.9.0", "v4.10.0", "v4.10.1", "v4.11.0-rc1", "nightly"]) == "v4.10.1"
    with pytest.raises(ValueError):
        newest(["v4.11.0-rc1"])


def test_toolchain_and_mathlib_pins_agree():
    toolchain = (ROOT / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert toolchain == f"leanprover/lean4:{pinned(LAKEFILE)}"
    assert version(pinned(LAKEFILE))


def test_repin_changes_only_the_mathlib_rev():
    new = repin(LAKEFILE, "v9.9.9")
    assert pinned(new) == "v9.9.9"
    assert new.replace("v9.9.9", pinned(LAKEFILE)) == LAKEFILE


def test_repin_does_not_touch_another_package():
    other = '[[require]]\nname = "mathlib"\n\n[[require]]\nname = "x"\nrev = "v1.0.0"\n'
    with pytest.raises(ValueError):
        repin(other, "v9.9.9")
