# Exact-distance three domination on square grids
[![Verify Lean Proof](https://github.com/takumitch1106/exact-distance-3-domination/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/takumitch1106/exact-distance-3-domination/actions/workflows/verify.yml)

**Request for independent verification · AI-generated proof candidate · Not peer reviewed**

This repository contains a proposed Lean proof for the square-grid question in Section 5 of [Das, Das and Sadhukhan, Exact-Distance Domination in Grid Graphs](https://arxiv.org/abs/2607.29648). No claim of priority, independent human verification or journal acceptance is made.

OpenAI ChatGPT generated the mathematical arguments, Lean sources, test programs and this summary in response to a request to investigate open problems. The build and test reports come from the same AI-assisted workflow. Human evaluation is still needed.

## Research manuscript

📄 [Read the mathematical proof (PDF, Draft v8)](./grid3_v8.pdf)

The manuscript presents the proposed mathematical argument,
including the component classification, overlap accounting,
periodic boundary analysis and asymptotic density bounds.

**Research status**
- Proposed density: 2/23
- Lean formalization: Completed for the square-grid bounds
- Automated verification: GitHub Actions
- Independent human review: Pending
- Publication status: Unpublished research draft

Feedback, corrections and references to prior work are welcome.
## What to check first

In [Grid3Walk.lean](Grid3Walk.lean), start with Adj, Walk and Shortest. Only four unit moves are allowed, with no wraparound. A walk of three steps is insufficient if a shorter walk exists. Admissible requires a witness only for an unselected vertex. Minimum uses duplicate-free lists and measures their length.

For a square of side n and minimum size k the proposed bounds are

    2 n² ≤ 23 k ≤ 2 n² + 368 n.

For positive integers q and n ≥ 16q+1 the integer inequalities in graphLimit imply 0 ≤ k/n² − 2/23 < 1/q. The real-valued interpretation is given here in prose. The upper density comes from the construction of Das, Das and Sadhukhan. The lower bound is the main claim for review.

- Does the definition match the original graph problem, including boundaries?
- Can the proof be rebuilt with the stated dependencies?
- Are you aware of earlier results implying this lower bound?

Please include a reference, a specific definition or a reproducible build error when possible. The number of axiom reports is not a count of independent proofs.

## Reproduction

Tested on Linux with Lean 4.16.0 and CPython 3.12.16. No Mathlib or Python dependencies. Use the [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.16.0) and put its bin directory on PATH. When using elan, set ELAN_TOOLCHAIN=leanprover/lean4:v4.16.0 in the environment so the temporary build also uses that version.

Run from this directory in a terminal.

```sh
python3 verify.py
```

The runner checks recorded digests, starts a fresh build in a temporary directory, promotes warnings to errors, compares all 219 axiom reports and checks both Python logs. Sampling can differ across Python versions. The file verify_log.txt records a successful run. No compiled Lean objects are shipped.

For a manual build in a clean copy, run the following commands.

```sh
export LEAN_PATH=.
lean -DwarningAsError=true -o Grid3Lower.olean Grid3Lower.lean
lean -DwarningAsError=true -o Grid3Density.olean Grid3Density.lean
lean -DwarningAsError=true Grid3Audit.lean
lean -DwarningAsError=true Grid3Walk.lean
python3 grid3_audit.py
python3 grid3_torus_check.py
```
