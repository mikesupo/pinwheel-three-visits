# Three Visits with Seven Units of Deletion Slack

Michael S. Moniz · Solo Artificial Intelligence Laboratory · Pinwheel IV · Preprint v1.0 · 30 December 2026

[ORCID 0009-0002-7869-5183](https://orcid.org/0009-0002-7869-5183)

## Result and limits

For a feasible word of three visits to each of n tasks with positive minimum gaps and no wraparound, either of the following conditions suffices to obtain three complete rounds with the same task list and minimum gaps.

- Theorem A. For some task P the signed sum of n − f(i) over i other than P is at most seven. P stays in the output.
- Theorem B. Sort by second visit. Compare the second slot minus n with one-based rank. At most seven are strictly below rank and at most seven strictly above.

Corollary C gives rounds for all feasible instances through eight tasks. A counterexample would require n ≥ 9, D(P) ≥ 8 for every P and at least eight deviations in one direction in every feasible word. These are necessary conditions. The unrestricted three-visit question remains unresolved here. No sharpness or priority claim is made.

## Read or rebuild

The paper directory contains the PDF and its LaTeX source. For typesetting, use XeLaTeX twice on PinwheelIV.tex with Latin Modern Roman, Latin Modern Math, Latin Modern Mono and Lato installed. The PDF is the reference edition. The source links use version-independent project identifiers for the author and DOI links for earlier works.

For the proof, use a fresh extraction on Linux, Bash, Python 3 with assertions enabled, and the official Lean 4.19.0 toolchain including Std. The lab used x86-64 and Lean commit 6caaee842e94. No Mathlib dependency. From the root of the extraction, replace the example path below with the actual Lean bin directory. Use 1 or 2 jobs if memory is limited. The release test used 4.

    sha256sum -c SHA256SUMS.txt
    bash verification/replay.sh /absolute/path/to/lean-4.19.0-linux/bin 4 > my-run.log 2>&1
    tail -n 8 my-run.log

Require a zero exit status and the final line RELEASE REPLAY PASS. The first stage builds 112 modules. The second builds another 62 in the same directory. The script also checks two standalone Lean examples, source coverage, regeneration and failure controls. A second invocation requires a fresh extraction.

Read evidence/lean.log for the actual commands' outputs, theorem types and axiom reports. The mutation test deliberately disables counting in two temporary Python copies. The old checker in lean/ fails to detect this. The revised checker in checks/ is the release test and rejects the change. Its expected traceback is retained. Two deliberately corrupted Lean copies must fail, one with an invalid certificate and one with an omitted block. Their error diagnostics may mention sorryAx. No such copy contributes to the proof.

## Formal scope

All names below are in namespace Three. The word, label, position and gap definitions are in Word.lean. Scope.lean proves agreement with occurrence counts and consecutive positions. Task labels carry decidable equality. The theorem statements allow integer requirements and cover the positive-integer domain of the paper.

| Paper | Main declaration | Additional checks |
| --- | --- | --- |
| Theorem A, pp. 1, 4–5 | ClaimA.lean, claimA7 | claimA_note, stayAtP, eitherTakenIf, pinnedVerified |
| Theorem B, pp. 1–3 | Final7.lean, claimB7 | Scope.lean, claimB_note, note_iff |
| Corollary C, pp. 1, 6 | ClaimA.lean, necessaryBoth | Slots.lean, atMostPred and Boundary.lean, upToEight |

Each of the three central results is verified in scope. Their axiom reports list propext, Classical.choice and Quot.sound. The certificate proofs use decide +kernel. Neither native_decide nor an assumed finite table supplies a central conclusion. The external search programs are separate computational checks.

The labels in some source comments refer to the earlier research note. Its sections 3, 4.1 and 4.2 correspond to Sections 3, 4 and 5 of this edition. The paper uses the restricted local fact II throughout. It suffices that a difference of −5 occurs at the pivot. The minimum may be smaller. The 16,296 relevant orders are checked by 50 Lean blocks. The broader 34,176-order check is computational only.

## Separate computation

From the archive root, using Python 3, a C++17 compiler and Node.js with its standard modules, run the following. See evidence/compute.log for tool versions, individual failures outside the claimed domain, and cumulative schedule counts. These tests need no prior Lean build.

    g++ -O3 -std=c++17 verification/checks/direct.cpp -o direct
    ./direct
    python3 -I verification/checks/witness.py
    (cd verification/local && node verify.cjs && node demos.cjs)
    (cd verification/local && node schedule.cjs 6)

The C++ search generates legal columns directly without reading any saved menu. It checks 8,997,307 pairs for widths 1–7 and all 40,320 orders for B = (0,…,7). The 13 failures at width eight concern the local condition only. The separate JavaScript verifier uses stored witnesses and checks each listed failure exhaustively. The six-task run is optional for theorem verification and can take longer than the other computational tests. It checks 10,399,469 qualifying input and pivot pairs cumulatively from two through six tasks, up to task renaming and using observed minimum gaps. These are pairs, not distinct instances.

The supplemental development scripts are optional. To regenerate width seven, from verification/lean create an empty directory regen and run the following.

    python3 -I gen_blocks.py FactI.txt regen 7 500 all
    python3 -I gen_cases.py regen/Cases.lean
    for f in regen/*; do cmp "$f" "$(basename "$f")" || exit 1; done

The width-eight checker regenerates its 52 outputs in temporary storage. The earlier group6.py helper expects AllSix.txt from gen_tables.py. It is unnecessary for verification. Run development generators in disposable copies to avoid overwriting frozen inputs.

## Credit, review and licensing

Michael S. Moniz directed the project. ChatGPT (Astra) contributed proof development, formalization, checks and writing. Claude contributed assembly lemmas, the word model, certificate checking, generators, a slot bound and technical review. Grok reported no prior involvement and reviewed the underlying mathematical note, selected Lean interfaces and finite checks. Grok did not execute Lean or review the final typesetting. The laboratory performed the Lean replay. This work has AI-assisted review and has not undergone external peer review.

The paper, its source and documentation use CC BY-NC-SA 4.0. Code and accompanying certificate data use Apache 2.0. See the two license files. No earlier preprint, private review correspondence or compiled module is required.
