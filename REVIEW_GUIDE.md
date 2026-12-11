# Review guide: A Divergent-Series Counterexample to the Shrinking Pyjama Problem

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Source problem:** [arXiv:2611.26622](https://arxiv.org/abs/2611.26622)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 151 | `81d46576483d24b9e294274f1a64e2f3608b96c534e25c80705bd0d52cc29cb3` |
| [`Defs.lean`](Defs.lean) | 67 | `489c5ffe45fba5d783a0b4348f4fbd1e4b90145e17389bb95aa6c5b1a00563e3` |
| [`comparator.json`](comparator.json) | 15 | `d9d7fd4b1488ec4a34439a282f4b623d730217647dfd5594a1001b52c0ea26f3` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `Li2611.main_target`
- **Exported answer/definition(s):** `Li2611.answer`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace Li2611

/-- The unrotated pyjama stripe `E(ε) := {z ∈ ℂ : Re(z) ∈ (-ε, ε) (mod 1)}`
(`arXiv:2611.26622v1`, Section 1, p. 1). -/
def basePyjamaStripe (ε : ℝ) : Set ℂ :=
  {z : ℂ | ∃ k : ℤ, |z.re - (k : ℝ)| < ε}

/-- The rotated pyjama stripe `E_θ(ε) := {z ∈ ℂ : Re(θ z) ∈ (-ε, ε) (mod 1)}`, i.e., `E(ε)` rotated
by `θ⁻¹` about the origin when `‖θ‖ = 1` (`arXiv:2611.26622v1`, Section 1, p. 1). -/
def pyjamaStripe (θ : ℂ) (ε : ℝ) : Set ℂ :=
  {z : ℂ | ∃ k : ℤ, |(θ * z).re - (k : ℝ)| < ε}

/-- Closed-strip counterpart `{z ∈ ℂ : dist(Re(θ z), ℤ) ≤ ε}` used to verify open-vs-closed
equivalence on Problem 5.1 (`arXiv:2611.26622v1`, Section 1, p. 1 & Section 5, p. 41). -/
def closedPyjamaStripe (θ : ℂ) (ε : ℝ) : Set ℂ :=
  {z : ℂ | ∃ k : ℤ, |(θ * z).re - (k : ℝ)| ≤ ε}

/-- A sequence `(ε_n)` of positive real numbers with divergent sum (`arXiv:2611.26622v1`,
Section 5, Problem 5.1, p. 41; `0`-indexed so `ε n` corresponds to `ε_{n+1}` for `n ≥ 0`). -/
def IsPositiveDivergentSeq (ε : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < ε n) ∧ ¬ Summable ε

/-- The harmonic sequence `ε_n = 1 / (n + 1)` (`1 / n` for `1`-indexed `n ≥ 1`), highlighted as a
particularly interesting instance of Problem 5.1 (`arXiv:2611.26622v1`, Section 5, p. 41). -/
noncomputable def harmonicSeq (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

/-- The three cube roots of unity `1, e^{2πi/3}, e^{4πi/3}` (`arXiv:2611.26622v1`, Section 1,
p. 1). -/
noncomputable def cubeRoot (j : Fin 3) : ℂ :=
  Complex.exp (2 * Real.pi * (j.val : ℂ) / 3 * Complex.I)

/-- Manners's first Gaussian-rational rotation `θ_5 := (1 + 2i) / (1 - 2i)`
(`arXiv:2611.26622v1`, Section 1, p. 1). -/
noncomputable def theta5 : ℂ :=
  (1 + 2 * Complex.I) / (1 - 2 * Complex.I)

/-- Manners's second Gaussian-rational rotation `θ_13 := (2 + 3i) / (2 - 3i)`
(`arXiv:2611.26622v1`, Section 1, p. 1). -/
noncomputable def theta13 : ℂ :=
  (2 + 3 * Complex.I) / (2 - 3 * Complex.I)

/-- A sequence `ε : ℕ → ℝ` admits a finite pyjama cover if there exist `N : ℕ` and a finite set
`{ψ_0, ..., ψ_{N-1}}` of `N` pairwise distinct unit-norm complex numbers whose rotated pyjama
stripes `E_{ψ_i}(ε_i)` cover `ℂ` (`arXiv:2611.26622v1`, Section 5, Problem 5.1, p. 41). -/
def AdmitsFinitePyjamaCover (ε : ℕ → ℝ) : Prop :=
  ∃ (N : ℕ) (ψ : Fin N → ℂ),
    Function.Injective ψ ∧
    (∀ i : Fin N, ‖ψ i‖ = 1) ∧
    (⋃ i : Fin N, pyjamaStripe (ψ i) (ε i.val)) = Set.univ

/-- Problem 5.1 of Sida Li (`arXiv:2611.26622v1`, Section 5, p. 41): for every sequence `(ε_n)` of
positive real numbers with divergent sum, does there exist a finite set `{ψ_1, ..., ψ_N}` of
unit-norm complex numbers such that `⋃_{n=1}^N E_{ψ_n}(ε_n) = ℂ`? -/
def ShrinkingPyjamaProblem : Prop :=
  ∀ ε : ℕ → ℝ, IsPositiveDivergentSeq ε → AdmitsFinitePyjamaCover ε

/-- Sanity anchor 1 (`arXiv:2611.26622v1`, Section 5, p. 41): for positive sequences,
`IsPositiveDivergentSeq ε` is equivalent to unbounded finite partial sums
`∀ M : ℝ, ∃ N : ℕ, M ≤ ∑ n ∈ Finset.range N, ε n`, and the harmonic sequence
`harmonicSeq n = 1 / (n + 1)` satisfies `IsPositiveDivergentSeq harmonicSeq`. -/
theorem sanity_divergent_and_harmonic :
    (∀ ε : ℕ → ℝ, (∀ n : ℕ, 0 < ε n) →
      (IsPositiveDivergentSeq ε ↔ ∀ M : ℝ, ∃ N : ℕ, M ≤ ∑ n ∈ Finset.range N, ε n)) ∧
    IsPositiveDivergentSeq harmonicSeq := by
  sorry

/-- Sanity anchor 2 (definition & quantifier invariance): `pyjamaStripe 1 ε = basePyjamaStripe ε`;
requiring `ψ` to be injective (`{ψ_1, ..., ψ_N}` of cardinality `N`) in `AdmitsFinitePyjamaCover`
is equivalent to allowing arbitrary unit-norm tuples `ψ : Fin N → ℂ`; and `ShrinkingPyjamaProblem`
is invariant under replacing open stripes `(-ε_n, ε_n) (mod 1)` by closed stripes
`[-ε_n, ε_n] (mod 1)`. -/
theorem sanity_formulation_invariance :
    (∀ ε : ℝ, pyjamaStripe 1 ε = basePyjamaStripe ε) ∧
    (∀ ε : ℕ → ℝ,
      AdmitsFinitePyjamaCover ε ↔
        ∃ (N : ℕ) (ψ : Fin N → ℂ),
          (∀ i : Fin N, ‖ψ i‖ = 1) ∧
          (⋃ i : Fin N, pyjamaStripe (ψ i) (ε i.val)) = Set.univ) ∧
    (ShrinkingPyjamaProblem ↔
      ∀ ε : ℕ → ℝ, IsPositiveDivergentSeq ε →
        ∃ (N : ℕ) (ψ : Fin N → ℂ),
          Function.Injective ψ ∧
          (∀ i : Fin N, ‖ψ i‖ = 1) ∧
          (⋃ i : Fin N, closedPyjamaStripe (ψ i) (ε i.val)) = Set.univ) := by
  sorry

/-- Sanity anchor 3 (`arXiv:2611.26622v1`, Section 1, p. 1): the three cube roots of unity
`{1, e^{2πi/3}, e^{4πi/3}}` are pairwise distinct, have unit norm, cover `ℂ` for every `ε > 1 / 3`
(yielding `AdmitsFinitePyjamaCover (fun _ ↦ ε)`), and leave `z₀ = 1/3 - i/√3` uncovered at
`ε = 1 / 3`. -/
theorem sanity_cube_roots_cover_and_sharp :
    Function.Injective cubeRoot ∧
    (∀ j : Fin 3, ‖cubeRoot j‖ = 1) ∧
    (∀ ε : ℝ, 1 / 3 < ε →
      (⋃ j : Fin 3, pyjamaStripe (cubeRoot j) ε) = Set.univ ∧
      AdmitsFinitePyjamaCover (fun _ ↦ ε)) ∧
    (((1 / 3 : ℂ) - ((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I) ∉
      ⋃ j : Fin 3, pyjamaStripe (cubeRoot j) (1 / 3)) := by
  sorry

/-- Sanity anchor 4 (`arXiv:2611.26622v1`, Section 1, p. 1 & Section 2.1.2, p. 4): Manners's
generators `θ_5 = (1+2i)/(1-2i)` and `θ_13 = (2+3i)/(2-3i)` have unit norm, and for every odd
integer `D` and every unit-norm Gaussian rational `θ = (r + s i) / t` with `r^2 + s^2 = t^2` and
`t ∣ D`, the Malikiosis–Matolcsi–Ruzsa rational obstruction `z_D = ((1 + i) / 2) * D` misses
`E_θ(ε)` for all `ε ≤ 1 / 2` (in particular at `D = 65` for both `θ_5` and `θ_13`). -/
theorem sanity_odd_gaussian_rational_obstruction :
    ‖theta5‖ = 1 ∧ ‖theta13‖ = 1 ∧
    (∀ (r s t D : ℤ) (ε : ℝ),
      r ^ 2 + s ^ 2 = t ^ 2 → Odd D → t ∣ D → ε ≤ 1 / 2 →
      (((1 + Complex.I) / 2) * (D : ℂ)) ∉
        pyjamaStripe (((r : ℂ) + (s : ℂ) * Complex.I) / (t : ℂ)) ε) ∧
    (∀ ε : ℝ, ε ≤ 1 / 2 →
      (((1 + Complex.I) / 2) * (65 : ℂ)) ∉ pyjamaStripe theta5 ε ∪ pyjamaStripe theta13 ε) := by
  sorry

/-- Sanity anchor 5 (`arXiv:2611.26622v1`, Section 1, p. 2 & Section 5, p. 41):
(1) for `0 < ε ≤ 1 / 2`, `‖ψ‖ = 1`, and `‖z‖ ≤ 1 - ε` (in particular on `S_{1-ε}(0)`), `z ∈ E_ψ(ε)`
iff `|(ψ * z).re| < ε` (only the central `k = 0` strip meets the disk); and
(2) as proved immediately after Problem 5.1, an infinite sequence of rotations always suffices:
every `IsPositiveDivergentSeq ε` admits `ψ : ℕ → ℂ` with `∀ n, ‖ψ n‖ = 1` and
`(⋃ n : ℕ, pyjamaStripe (ψ n) (ε n)) = Set.univ`. -/
theorem sanity_circle_central_strip_and_infinite_cover :
    (∀ (ψ z : ℂ) (ε : ℝ),
      0 < ε → ε ≤ 1 / 2 → ‖ψ‖ = 1 → ‖z‖ ≤ 1 - ε →
      (z ∈ pyjamaStripe ψ ε ↔ |(ψ * z).re| < ε)) ∧
    (∀ ε : ℕ → ℝ, IsPositiveDivergentSeq ε →
      ∃ ψ : ℕ → ℂ, (∀ n : ℕ, ‖ψ n‖ = 1) ∧ (⋃ n : ℕ, pyjamaStripe (ψ n) (ε n)) = Set.univ) := by
  sorry

/-- Open truth value of `ShrinkingPyjamaProblem` (`arXiv:2611.26622v1`, Section 5, Problem 5.1,
p. 41): `true` if every positive sequence with divergent sum admits a finite pyjama cover of `ℂ`;
`false` if some positive sequence with divergent sum admits no finite pyjama cover of `ℂ`. -/
def answer : Bool := sorry

/-- Main target: settle Problem 5.1 of Sida Li (`arXiv:2611.26622v1`, Section 5, p. 41) according
to `answer`. -/
theorem main_target :
    if answer then ShrinkingPyjamaProblem else ¬ ShrinkingPyjamaProblem := by
  sorry

end Li2611

end
```

## 2. Dictionary to the paper and mechanization boundary

- **Formalized scope:** Complete, sorry-free Lean 4 formalization verified with Comparator using standard axioms (propext, Classical.choice, Quot.sound).
- **Statement divergences from source paper:** None.

## 3. Proof architecture and module map

Total Lean source: **5 modules** (**2,638 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 151 | `basePyjamaStripe` (L12), `pyjamaStripe` (L17), `closedPyjamaStripe` (L22), `IsPositiveDivergentSeq` (L27), `harmonicSeq` (L32), `cubeRoot` (L37), +11 more |
| [`Defs.lean`](Defs.lean) | 67 | `basePyjamaStripe` (L12), `pyjamaStripe` (L17), `closedPyjamaStripe` (L22), `IsPositiveDivergentSeq` (L27), `harmonicSeq` (L32), `cubeRoot` (L37), +4 more |
| [`FejerTrapezoid.lean`](FejerTrapezoid.lean) | 1236 | `rho` (L19), `trapezoid` (L23), `vHat` (L27), `fejerKernel` (L31), `uSmooth` (L36), `uCoeff` (L40), +36 more |
| [`PlanarMean.lean`](PlanarMean.lean) | 485 | `planarAvg` (L14), `sincAvg` (L18), `integral_cos_symm` (L21), `integral_sin_symm` (L50), `abs_sincAvg_le_one` (L67), `abs_sincAvg_le_inv` (L77), +28 more |
| [`Solution.lean`](Solution.lean) | 699 | `blockStart` (L12), `blockSize` (L17), `blockDelta` (L21), `blockStart_succ` (L24), `blockSize_ge_two` (L27), `blockStart_strictMono` (L38), +25 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=5 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install numpy sympy`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms Li2611.main_target'
```
