# rm-hodge

Lean 4 formalization and computation scripts for the paper *The Hodge and Tate Conjectures from the Closure Principles of Relational Mathematics*.

## What the check establishes, and what it does not

Lean checks that the Hodge conjecture follows from named hypotheses. `RMHodge.hodge` proves that, from `PrinciplesFinite` (the three principles over finite fields), `CitedComplex` (Rosenschon–Srinivas) and `PlacesModel` (places close together, for models), every complex variety satisfies the rational Hodge conjecture in every codimension; `RMHodge.tate` proves the Tate conjecture over finite fields from `PrinciplesFinite` and `CitedFinite`. The linear algebra of closure at the eigenvalue 1, the invariant lift through a Gysin map, the three-level argument and closure at a finite depth are proved from Mathlib. Lean does not check the cited theorems, and the varieties and their cohomology enter as structures (`FiniteFieldSetting`, `PencilData`, `PencilCohomology`, `ComplexSetting`); it does not check the derivation of the principles from the axioms, which is given in the paper. No declaration in these files uses `Classical` directly; `Classical.choice` enters only through Mathlib (p-adic numbers, dimensions of vector spaces, indices of subgroups), as `#print axioms` shows.

## Files

| File | Contents |
|---|---|
| `RM_Logic.lean` | Excluded middle and natural-number description as named principles. Lean core only. |
| `RM_Hodge.lean` | The chain: closure at the eigenvalue 1, the three levels, closure at a finite depth, Step 1 (Tate over finite fields) and Step 2 (the place at infinity). Main theorems `RMHodge.hodge` and `RMHodge.tate`. |
| `RM_Hodge_Audit.lean` | `#print axioms` for the main theorems and a scan of all `RMHodge.*` and `RMLogic.*` declarations for direct uses of `Classical`. |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Build setup: Lean 4.34.1, Mathlib v4.34.1. |
| `scripts/carriers/` | Remark (computed), finite places: Frobenius traces and characteristic polynomials of the double plane X13, their factorisation over Q(√13), the polynomial expressing √13 in Frobenius, and the supersingular primes. Saved outputs and a summary (`RESULTS.md`). |
| `scripts/periods/` | Remark (computed), periods: periods of X13 to 45 digits from its elliptic fibration, the real-multiplication matrix and the order of real multiplication. Saved intermediate results (`.pkl`). |

## Build

1. Install `elan`: `curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh`
2. In this folder:

```
lake exe cache get   # downloads the Mathlib build cache
lake build           # builds RM_Logic, RM_Hodge, RM_Hodge_Audit
```

The audit messages (axioms and the scan count) are printed while `RM_Hodge_Audit.lean` is built.

## Rerunning the scripts

The scripts use Python 3 with `numpy`, `mpmath` and `cypari2` (PARI/GP). Run each from inside its folder, since the scripts read files next to them.

Frobenius on X13 (finite places):

```
cd scripts/carriers
python3 count.py 17 3        # traces of Frobenius^k on T at p = 17, k = 1..3 (see traces.txt)
python3 fast2.py 17 23 29    # the same traces, faster
python3 charpoly.py          # characteristic polynomials from traces.txt, factored over Q and Q(sqrt 13)
python3 solveP.py            # sqrt 13 as a polynomial in Frobenius at p = 17
python3 ip.py fast13.txt 13  # Frobenius bound on the index at each prime (see ip13.txt)
```

Periods of X13:

```
cd scripts/periods
python3 tube.py              # tube cycles -> tubes.pkl
python3 thimble.py           # thimbles -> thimbles.pkl
python3 module.py            # period module -> module.pkl
python3 order.py             # relations in the period module
python3 check.py             # real-multiplication matrix M with M^2 = 13 -> MG.pkl
python3 full.py; python3 full2.py; python3 full3.py; python3 form2.py   # full period lattice and the order of real multiplication
```

The `.txt` and `.pkl` files are saved outputs of these runs.

## Paper

T. Eyo, *The Hodge and Tate Conjectures from the Closure Principles of Relational Mathematics*, preprint, Zenodo, 2026, doi:10.5281/zenodo.TBD-HODGE.

## How to cite

T. Eyo, *rm-hodge: Lean 4 formalization for the Hodge conjecture in Relational Mathematics*, 2026, doi:10.5281/zenodo.TBD-CODE-HODGE.

## Licence

Copyright 2026 Timothy Eyo. Licensed under the Apache License, Version 2.0. See `LICENSE`.
