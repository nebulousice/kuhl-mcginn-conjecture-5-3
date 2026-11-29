-- Root module of the standalone Lean project for this result.
-- It imports only the Kuhl–McGinn file. Pipeline/KuhlMcGinn/Main.lean imports only
-- Mathlib.Data.Fintype.Basic and ends with the `#print axioms` lines that
-- scripts/lean_check.sh checks.
-- Pipeline/KuhlMcGinn/Main.lean is a byte-identical copy of the file that passed
-- `scripts/lean_check.sh KuhlMcGinn` in the author's original working repository on
-- 2026-11-27 (sha256 15adbddbf4775d77c6d76a8053fd12f3f6ed6ce32f73895e694d0e4c8e826e6c).
-- lean-toolchain, lakefile.toml and lake-manifest.json are copies of that repository's files.
import Pipeline.KuhlMcGinn.Main
