# Verification

## Lean and Comparator

Use elan with the [pinned toolchain](../lean-toolchain). The [Lake manifest](../lake-manifest.json) pins Mathlib and its dependencies. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

[Challenge](../Palomar/Challenge.lean) imports Mathlib, supplies the definitions and leaves the compared proofs as `sorry`. These declarations produce the expected warnings. [Solution](../Palomar/Solution.lean) imports the [library](../Shellsort.lean) and proves the same statements. The modules share declaration names and must be compiled separately.

The [axiom audit](../scripts/Audit.lean) imports every proof module with `import all` and checks private helpers as well as public results. It fails on any dependency outside `propext`, `Classical.choice` and `Quot.sound`. The [consistency check](../scripts/check_sync.py) compares the shared definitions and statement text, the Comparator and metadata lists, audit imports, result tables, local Markdown links and TeX inputs.

Comparator needs Linux with bubblewrap and permission to use unprivileged user namespaces. The command above runs Lean's kernel and NanoDa. For a local con-ron replay, write a separate configuration under the build directory and use the same Comparator command with its path.

```sh
python3 - <<'PY'
import json
from pathlib import Path

config = json.loads(Path("Palomar/comparator.json").read_text())
config.pop("enable_nanoda")
config["external_kernels"] = {"con-ron": ["con-ron"]}
Path(".lake/conron.json").write_text(json.dumps(config))
PY
lake env lake comparator --config=.lake/conron.json
```

## Finite experiments

Use Python 3.10 or later with its standard library, a POSIX shell, `diff`, `mktemp` and a C++17 compiler. Set `CXX` to choose the compiler. The [runner](../scripts/check.sh) keeps each run under `.lake/checks/`.

```sh
sh scripts/check.sh
```

| Verifier | What it tests |
| --- | --- |
| [Binary audit](../scripts/binary_audit.py) | Packed binary inputs, the triangular swap condition and the truncated Pratt suffix. |
| [Displacement](../scripts/displacement_audit.py) | Breadth-first search for minimal same-sign representations and simulation of the cycle. |
| [Running gcd](../scripts/gcd_bounds.py) | Permutation and gap-table enumeration with integer enclosures of square roots. |
| [Uncertainty](../scripts/uncertainty.py) | Weighted binary thresholds, rank cuts and displacement bounds. |
| [Constructions](../scripts/constructions.cpp) | Triangular comparisons, marking invariance, displacement and whole-array examples. |

Each Python output must match the adjacent text file. The C++ checks enforce their own assertions. [Example output](../scripts/constructions.txt) includes shuffled arrays whose exact counts can depend on the C++ standard library. For short exploratory runs use `python3 scripts/binary_audit.py 6` or `python3 scripts/uncertainty.py 7`. None of the programs supplies a premise to the Lean proofs.

## Manuscript and workflows

The [paper guide](paper/README.md) gives the pdfLaTeX commands. [Lean CI](../.github/workflows/lean.yml) runs the build, experiments, audit, consistency checks and Comparator, and compiles the manuscript in a separate job.

The [manual preflight](../.github/workflows/palomar-preflight.yml) uses the [Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission) in full mode at the selected GitHub revision. Its inputs include the caller's authorization relationship. The public GitHub workflow requires a publicly readable commit. A local build or a run on another revision cannot establish its outcome.

| Field | Repository value |
| --- | --- |
| Repository | `vltanh/lean4-shellsort` |
| Comparator | [`Palomar/comparator.json`](../Palomar/comparator.json) |
| Metadata | [`Palomar/formalization.yaml`](../Palomar/formalization.yaml) |
| Challenge | `Palomar.Challenge` |
| Solution | `Palomar.Solution` |
