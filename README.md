# Erdős Problem #169 — Verified Lean 4 Lower Bound `f(4) > 4.441121944348`

A standalone, kernel-verified Lean 4 proof establishing the strict lower bound

$$f(4) > \frac{4441121944348}{1000000000000} = 4.441121944348$$

for the length-four extremal reciprocal sum $f(4)$ in **Erdős Problem #169**, together with an independent exact Python verifier and full CI reproducibility.

## Scope & honest framing

- **What is proved (Lean 4 kernel-verified):** Against the verbatim `Erdos169.f` and `Set.IsAPOfLengthFree` definitions from `google-deepmind/formal-conjectures` (commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`), we prove:
  - `Record.no_four`: the explicit finite set $S = ((1 + K(96)) \setminus B) \cup A$ of cardinality $21^{96} - 271$ (960 additions in `greedyA.txt`, 1,231 deletions in `greedyB.txt`) contains no nontrivial 4-term arithmetic progression.
  - `Record.finite_bound`: $\frac{4441121944348}{1000000000000} < \sum_{x \in S} \frac{1}{x}$.
  - `Record.precise`: `ENNReal.ofReal ((4441121944348 : ℝ) / 1000000000000) < Erdos169.f 4` (with corollaries `Record.target` for `444112194 / 100000000` and `Record.shorter` for `444112 / 100000`).
  - `Record.transfer` & `Record.strict_lower`: general transfer from a finite 4-AP-free offset set to `Erdos169.f 4`.
- **Independent exact interval check (`check.py`):** Pure arbitrary-precision Python integer/Fraction arithmetic independently verifies 4-AP-freeness of $S$ (824,226 bounded AP candidates checked, 0 tail-carry failures) and certifies the tighter finite lower endpoint `4.441121944348811491565853202876...`.
- **What is NOT claimed:** The general open question of Erdős Problem #169 in `google-deepmind/formal-conjectures`:
  ```lean
  Tendsto (fun k ↦ f k / ENNReal.ofReal (Real.log (Erdos138.W k))) atTop (𝓝 ⊤)
  ```
  (`Erdos169.erdos_169`) remains **open**. No statement about the $k \to \infty$ asymptotics follows from a fixed-$k = 4$ lower bound, and there is no upstream theorem to bridge against.

## Prior work & witness provenance

This result builds directly on prior constructions and records for $f(4)$:

| Benchmark / Construction | Reference | Certified $f(4)$ lower bound | Role in this repository |
|---|---|---|---|
| Base-55 Kempner set $1 + K(D, 55)$ | A. Walker, `arXiv:2203.06045v2` (Sep 2025; after Walker & Walker, `arXiv:1809.02430`) | `4.439753369...` | Supplies the 21-digit base-55 alphabet $D$ and 96-digit base set $K(96)$ |
| Simultaneous 13-cone self-similar surgery | Shlok Bendkule, aiXiv / `l4rp7/formal-conjectures-proofs` (Dec 2026) | `4.441002127480` | Prior benchmark compared in `check.py` (`AIXIV_BENCHMARK`) |
| Carry-automaton finite augmentation | `toomasb/erdos-169-records`, commit `9d393393c4` (Dec 2026) | `4.441075091460076244364487357080` | Source of the initial finite edit set and benchmark compared in `check.py` (`TOOMASB_RECORD`) |
| **This repository (`v0.1.0`)** | 960 additions (`greedyA.txt`) and 1,231 deletions (`greedyB.txt`) on $1 + K(96)$ ($|S| = 21^{96} - 271$) | **`4.441121944348`** (Lean 4); `4.44112194434881149...` (exact Python lower endpoint) | Kernel-verified in Lean 4 (`Record.precise`) + standalone Python verifier |

See [Proof.md](Proof.md) for the complete mathematical proof, certificate architecture, and polynomial-potential argument.

## Pinned upstream definitions & toolchain

- **Toolchain:** Lean `v4.34.1` (`project/lean-toolchain`), Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`project/lake-manifest.json`).
- **Upstream pin:** `google-deepmind/formal-conjectures` commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (Apache-2.0). `project/Record/Definitions.lean` copies the six upstream declarations (`Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Erdos169.reciprocalSum`, `Erdos169.f`, `Erdos169.reciprocalSum_le_f`) verbatim from:
  - `FormalConjectures/ErdosProblems/169.lean` — SHA-256 `8767da5a3a8be6b7c1099d5f11cab67e93fe4e82f4a50053f0df72edda11493b`
  - `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` — SHA-256 `def47ca6e921c684f5b90fab64aee3eda43b04b0b82bc5ae510207ebb1262a94`

## One-command verification

Requires Python 3.10+ (standard library only) and `elan` (for Lean `v4.34.1`):

```sh
bash verify.sh
```

`verify.sh` runs five self-contained stages with zero external tooling dependencies:

1. **Python negative controls & full exact check:** `python3 check.py --self-test && python3 check.py` (9/9 corruption controls rejected—duplicates, out-of-range values, and edit collisions on both `A` and `B`, two planted 4-APs, and a false lower bound—followed by exact 4-AP checking and 62-digit integer-moment interval arithmetic).
2. **Static Lean source scan:** scans all 13 `project/Record/*.lean` files and `project/lakefile.toml` for `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, metaprogramming, or compiler overrides.
3. **Lean 4 build:** fetches the pinned Mathlib cache (if needed) and runs `lake build Record.Verify Record.Main Record.Transfer Record.Exclusion`.
4. **Kernel replay (`leanchecker`):** independently replays all 13 `Record.*` modules in the Lean kernel.
5. **Out-of-band axiom audit (`scripts/GateAudit.lean`):** loads all 13 built modules as data (`loadExts := false`) and verifies that all 11 primary theorems (`Record.all_checked`, `Record.distinct`, `Record.precise`, `Record.target`, `Record.shorter`, `Record.finite_bound`, `Record.no_four`, `Record.exclusion`, `Record.transfer`, `Record.strict_lower`, `Erdos169.reciprocalSum_le_f`) are genuine theorems depending only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

To test deterministic regeneration of the untrusted Lean certificate tables from `greedyA.txt` and `greedyB.txt` (the Lean kernel verifies every certificate without trusting `make.py`):

```sh
python3 make.py
git diff --exit-code project/Record/Data.lean project/Record/Verify.lean project/Record/Exact.lean
```

## Repository layout

| Path | Role |
|---|---|
| `Proof.md` | Self-contained mathematical write-up, prior-work provenance, and proof structure |
| `greedyA.txt`, `greedyB.txt` | Raw witness edit lists: 960 positive-integer additions (`A`) and 1,231 deletions (`B`) |
| `check.py` | Independent exact Python 3.10+ verifier (bounded APs, tail carries, 62-digit moments, 9 negative controls) |
| `make.py` | Untrusted generator emitting `project/Record/{Data,Verify,Exact}.lean` from `greedyA.txt` & `greedyB.txt` |
| `project/Record/*.lean` | 13 verified Lean 4 modules (`Definitions`, `Transfer`, `Engine`, `Digits`, `Masks`, `Tests`, `Exclusion`, `Potential`, `Estimate`, `Data`, `Exact`, `Verify`, `Main`) |
| `project/lakefile.toml`, `project/lean-toolchain`, `project/lake-manifest.json` | Pinned Lean `v4.34.1` and Mathlib build configuration |
| `verify.sh`, `scripts/GateAudit.lean` | Self-contained one-command verification script and out-of-band axiom auditor |
| `.github/workflows/ci.yml` | GitHub Actions CI running `bash verify.sh` on `main`, tags `v*`, and pull requests |
| `palomar/formalization.yaml` | Palomar registry metadata draft (prepared for human review) |
| `LICENSE`, `NOTICE`, `CITATION.cff` | Apache-2.0 license, upstream attribution notice, and citation metadata |

## AI involvement & review

- Witness refinement, Lean 4 certificate formalization, and independent Python verifier were developed with AI assistance.
- Prior to release, an independent read-only cross-family blind referee audited `Proof.md`, all 13 Lean 4 modules, `check.py`, `make.py`, and the witness data for mathematical soundness, Lean statement fidelity, non-vacuity, and arithmetic rigor (0 fatal objections; prior-work attribution and edit-count documentation resolved in this release).
- Reviewed and published by Nicolas Fernando Martini (`rolottr`).

## License & citation

Licensed under the [Apache License, Version 2.0](LICENSE) (`Copyright 2026 Nicolas Fernando Martini`). See [NOTICE](NOTICE) for verbatim attribution of `google-deepmind/formal-conjectures` (`project/Record/Definitions.lean`) and prior mathematical work, and [CITATION.cff](CITATION.cff) for citation metadata.

Contact: open an issue in this repository, or email `nmartini.dev@gmail.com`.
