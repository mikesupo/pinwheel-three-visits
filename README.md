# Three Visits with Seven Units of Deletion Slack

**Pinwheel IV · Preprint v1.0 · 30 December 2026**

[Michael S. Moniz](https://orcid.org/0009-0002-7869-5183) · Solo Artificial Intelligence Laboratory

[Read the paper](source/paper/SAIL_Pinwheel_IV_v1_0.pdf) · [Try the nine-task example](https://suposystem.ai/research/pinwheel-three-visits/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25820751) · [Download the verification ZIP](SAIL_Pinwheel_IV_Verification_v1_0.zip)

Each task needs three visits with a minimum gap between successive visits. If there is a feasible schedule, can we arrange it into three consecutive rounds, each containing every task exactly once?

For **up to eight tasks**, the answer is yes. Two sufficient conditions also apply to larger instances. The unrestricted three-visit question remains open in this work.

| Result | Guarantee | Lean 4.19.0 |
| --- | --- | --- |
| A · Deletion slack | Complete rounds exist if the signed sum of n − f(i) over all tasks except some P is at most seven. P remains in the schedule. | [claimA7](source/verification/lean/ClaimA.lean) |
| B · Second visits | Subtract n from each second-visit slot and compare it with its rank in second-visit order. At most seven strictly below and at most seven strictly above suffice. | [claimB7](source/verification/lean/Final7.lean) |
| C · Eight tasks | A counterexample requires at least nine tasks and must escape both tests. | [upToEight](source/verification/lean/Boundary.lean) and [necessaryBoth](source/verification/lean/ClaimA.lean) |

## Reproduce the results

The [source directory](source/) is an exact extraction of the verification ZIP deposited on Zenodo. It includes the paper, LaTeX, proofs, certificates, independent checks and logs. From a fresh clone on Linux with Lean 4.19.0 and Python 3, set `BIN` to the absolute path of the Lean bin directory and run

```bash
sha256sum -c SHA256SUMS
cd source
sha256sum -c SHA256SUMS.txt
bash verification/replay.sh "$BIN" 2
```

The final line must be `RELEASE REPLAY PASS` with exit status zero. Two deliberately corrupted proofs must fail. See the [full replay guide](source/README.md) for expected diagnostics and separate C++, Python and Node.js checks.

The central results use kernel-checked certificates. The wider enumeration of 34,176 orders at width eight is a separate computation. The proof needs only the 16,296 orders containing the specified difference of −5.

## Citation and credit

Michael S. Moniz (2026). *Three Visits with Seven Units of Deletion Slack*. Version 1.0. Zenodo. [10.5281/zenodo.25820751](https://doi.org/10.5281/zenodo.25820751).

Michael S. Moniz directed the research. ChatGPT (Astra) contributed proofs, formalization, computations and writing. Claude contributed proof components and technical review. Grok reviewed the underlying note and selected interfaces and performed finite checks. The laboratory ran Lean. The preprint received AI-assisted review and has not undergone external peer review.

© 2026 Michael S. Moniz. [Paper, LaTeX and documentation](LICENSE-PAPER.txt) under CC BY-NC-SA 4.0. [Code and supporting certificate data](LICENSE-CODE.txt) under Apache 2.0.

Earlier papers · [Pinwheel I](https://doi.org/10.5281/zenodo.25315527) · [Pinwheel II](https://doi.org/10.5281/zenodo.25471237) · [Pinwheel III](https://doi.org/10.5281/zenodo.25515690)
