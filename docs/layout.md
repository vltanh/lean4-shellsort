# Repository guide

Start with the [statements](../Palomar/Challenge.lean) for the formal claims and the [result map](results.md) for their relation to the [paper](paper/main.pdf). [Shellsort.lean](../Shellsort.lean) imports the proof library. The [Solution](../Palomar/Solution.lean) gives the theorem that discharges each statement.

## Following a proof

| Question | Where to look |
| --- | --- |
| What exactly does a pass count? | [Defs](../Shellsort/Defs.lean) defines the chain score and count. [Chains](../Shellsort/Chains.lean) proves the threshold characterization and order preservation. [Inversions](../Shellsort/Inversions.lean) relates the count to pairs and adjacent swaps. |
| Why can a shortest same-sign representation overestimate the work? | [Claim](../Shellsort/Claim.lean) evaluates the insertion trace and computes the required shortest representations. The [trace diagram](figures/trace.svg) follows the displaced ranks. |
| Why does a long table sometimes cost little? | [Pratt](../Shellsort/Pratt.lean) bounds the suffix. [Counterexample](../Shellsort/Counterexample.lean) puts gaps near the full length in front of it. |
| What if the largest gap is only half the length? | [Triangle](../Shellsort/Triangle.lean) gives the ballot condition. [Rotation](../Shellsort/Rotation.lean) bounds its probability. [Half](../Shellsort/Half.lean) sums the pass, [Series](../Shellsort/Series.lean) sums the table and [Separation](../Shellsort/Separation.lean) proves the ratio and probability statements. |
| How much uncertainty must remain? | [Association](../Shellsort/Association.lean) compares dependent counts with independent ones. [Moments](../Shellsort/Moments.lean), [Interlace](../Shellsort/Interlace.lean) and [SortedBits](../Shellsort/SortedBits.lean) give the one-pass recurrence. |
| How does uncertainty force work? | [Cuts](../Shellsort/Cuts.lean) charges each exchange. [Transport](../Shellsort/Transport.lean) preserves order between coupled words. [Bridge](../Shellsort/Bridge.lean) and [Execution](../Shellsort/Execution.lean) translate those facts into the inequalities of [PassBound](../Shellsort/PassBound.lean). |
| Why does the distribution average over permutations? | [Sampling](../Shellsort/Sampling.lean) and [Draws](../Shellsort/Draws.lean) give the finite random model. [Uniform](../Shellsort/Uniform.lean) and [LogPasses](../Shellsort/LogPasses.lean) bound plans. [Refinement](../Shellsort/Refinement.lean) realizes each valid table as a plan. |

## Supporting material

- [Manuscript source](paper/) contains the main file, sections, appendix and references. [Prior work](prior-work.md) compares the cost models and related formalizations.
- [Verification](verification.md) covers the [finite experiments](../scripts/check.sh), [axiom audit](../scripts/Audit.lean) and [consistency checks](../scripts/check_sync.py).
- [Lean CI](../.github/workflows/lean.yml) checks the proofs, experiments and manuscript. [Mechanical preflight](../.github/workflows/palomar-preflight.yml) is a manually dispatched workflow.
- [Comparator](../Palomar/comparator.json) selects the declarations. [Metadata](../Palomar/formalization.yaml) specifies their sources, scope and alignment. [Credits](CREDITS.md) records the development and review.
