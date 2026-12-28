import Mathlib
import RM_Logic

/-!
# The Hodge conjecture in Relational Mathematics

This file checks the deduction of Theorem 11 of the Hodge research log (sections 22 Dec (11) and
22 Dec (12), "Step 1 rebuilt through Sha"): for every smooth projective complex variety `X` and
every codimension `n`, every rational Hodge class of type `(n, n)` on `X` is algebraic.

The proof has two steps.

* **Step 1 (finite places).** For every smooth projective variety over a finite field and every
  codimension, the Tate conjecture holds. The proof is an induction on the dimension through a
  Lefschetz pencil. Codimension 1 uses Geisser's theorem and Theorem 2.2 (one finite depth) for Sha; codimension `d - 1`
  uses Tate–Milne; the middle codimensions split a Tate class along the three Leray levels of the
  pencil, using places close together (level 0), Proposition 5.2 for Bloch–Kato Sha (level 1)
  and laws come together for Frobenius at the eigenvalue `1` (level 2).
* **Step 2 (`∞`).** Through Rosenschon–Srinivas, Tate at a closed point of a model says that
  Lichtenbaum cycles fill the closed classes there. Places close together, for the closed points
  of a model over a finitely generated ring, carries this to `∞`, and Rosenschon–Srinivas
  Theorem 1.1(a) turns it into the rational Hodge conjecture.

What is proved here from Mathlib (Sections 1 to 4):

* the linear algebra of closure at the eigenvalue `1`: "no partial closure" for a Frobenius `F`
  gives `ker (F - 1)^k = ker (F - 1)` for every `k ≥ 1`, the splitting
  `ker (F - 1) ⊕ range (F - 1)` in finite dimension, and the lifting of an invariant class through
  an equivariant Gysin map to an invariant class;
* the three-level argument: a closed class that can be cleared level by level is algebraic;
* closure at a finite depth: a subgroup of finite index `N` contains `N • x` for every `x`
  (Theorem 2.2: multiplying by `N` is scaling to depth `N`), and index `1` means the subgroup is
  everything.

What enters as named hypotheses (Mathlib does not define these objects or prove these theorems):

* `FiniteFieldSetting`, `PencilData`, `PencilCohomology`, `ComplexSetting`: the varieties, their
  pencils, the `ℓ`-adic cohomology of a pencil with its Frobenius, Leray filtration and Gysin map,
  and the models of complex varieties.
* Cited theorems, `CitedFinite` and `CitedComplex`: the trivial codimensions, the blow-up
  projector, Geisser (arXiv:1801.02406, Theorem 1.1), Tate–Milne (Milne, *The Tate conjecture over
  finite fields*, Theorem 1.5, with Tate's `E¹`), the Leray and Gysin facts of the pencil,
  Rosenschon–Srinivas Theorems 1.1(a) and 1.4.
* The three theorems on closure of the paper (Section 2), as `PrinciplesFinite` and `PlacesModel`:
  one finite depth for a gluing defect (Theorem 2.2, from A2, A7 and A6, for the whole group),
  places close together (Theorem 2.3, from A3, used from the closed points in through A2, A4 and
  A8) for points of a model, and laws come together (Theorem 2.4, from A5 and A8) for Frobenius.
  The paper proves them; here they enter as hypotheses.

Logic (paper, Section 2): excluded middle enters as the named hypothesis `RMLogic.ExcludedMiddle`;
no declaration of this file uses `Classical` directly (checked in `RM_Hodge_Audit.lean`).

Written 22 December 2026; wording revised 28 December 2026 to match the paper.
-/

noncomputable section

namespace RMHodge

/-! ## 1. Closure at the eigenvalue `1` (Proposition 4.2) -/

section Closure

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The closer of a Frobenius `F`: the map `F - 1`, whose kernel is the space of closed
(Frobenius-fixed) classes. -/
def closer (F : V →ₗ[K] V) : V →ₗ[K] V := F - LinearMap.id

/-- **Partial closure.** A class `v` closes only modulo a nonzero closed class `c`:
`(F - 1) v = c ≠ 0` and `(F - 1) c = 0`. -/
def PartialClosure (F : V →ₗ[K] V) : Prop :=
  ∃ v : V, closer F v ≠ 0 ∧ closer F (closer F v) = 0

/-- **Laws come together (Theorem 2.4), for a Frobenius:** no partial closure. -/
def NoPartialClosure (F : V →ₗ[K] V) : Prop := ¬ PartialClosure F

variable {F : V →ₗ[K] V}

theorem closer_apply (v : V) : closer F v = F v - v := rfl

/-- A class killed by `(F - 1)²` is closed. -/
theorem closed_of_closer_sq [RMLogic.ExcludedMiddle] (h : NoPartialClosure F) {v : V}
    (hv : closer F (closer F v) = 0) : closer F v = 0 :=
  RMLogic.byContradiction fun hne => h ⟨v, hne, hv⟩

/-- **Proposition 4.2 (semisimplicity at the eigenvalue `1`).** With no partial closure,
`ker (F - 1)^k = ker (F - 1)` for every `k ≥ 1`: generalised closed classes are closed. -/
theorem closed_of_closer_pow [RMLogic.ExcludedMiddle] (h : NoPartialClosure F) :
    ∀ k : ℕ, ∀ v : V, (closer F)^[k + 1] v = 0 → closer F v = 0 := by
  intro k
  induction k with
  | zero => intro v hv; simpa using hv
  | succ k ih =>
    intro v hv
    have h1 : (closer F)^[k + 1] (closer F v) = 0 := by
      rw [← Function.iterate_succ_apply]; exact hv
    exact closed_of_closer_sq h (ih _ h1)

/-- With no partial closure, a closed class in the range of `F - 1` is zero. -/
theorem closed_inter_range_eq_zero [RMLogic.ExcludedMiddle] (h : NoPartialClosure F) {x : V}
    (hx : closer F x = 0) (hr : x ∈ LinearMap.range (closer F)) : x = 0 := by
  obtain ⟨y, rfl⟩ := hr
  exact closed_of_closer_sq h hx

theorem disjoint_ker_range [RMLogic.ExcludedMiddle] (h : NoPartialClosure F) :
    Disjoint (LinearMap.ker (closer F)) (LinearMap.range (closer F)) := by
  rw [Submodule.disjoint_def]
  intro x hk hr
  exact closed_inter_range_eq_zero h (LinearMap.mem_ker.mp hk) hr

/-- In finite dimension, no partial closure splits the space as
`ker (F - 1) ⊕ range (F - 1)`. -/
theorem ker_sup_range [RMLogic.ExcludedMiddle] [FiniteDimensional K V] (h : NoPartialClosure F) :
    LinearMap.ker (closer F) ⊔ LinearMap.range (closer F) = ⊤ := by
  apply Submodule.eq_top_of_disjoint _ _ _ (disjoint_ker_range h)
  rw [add_comm]
  exact (LinearMap.finrank_range_add_finrank_ker (closer F)).ge

/-- Every class is a closed class plus an element of the range of `F - 1`. -/
theorem exists_closed_add_range [RMLogic.ExcludedMiddle] [FiniteDimensional K V]
    (h : NoPartialClosure F) (v : V) :
    ∃ v₀ : V, closer F v₀ = 0 ∧ ∃ w : V, v = v₀ + closer F w := by
  have hv : v ∈ LinearMap.ker (closer F) ⊔ LinearMap.range (closer F) := by
    rw [ker_sup_range h]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hv
  obtain ⟨w, rfl⟩ := hb
  exact ⟨a, LinearMap.mem_ker.mp ha, w, hab.symm⟩

end Closure

/-! ## 2. Lifting an invariant class through a Gysin map (level 2) -/

section Gysin

variable {K W H : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]

/-- **Invariant lift.** Let `g : W → H` commute with Frobenius, and let neither side admit partial
closure, `W` finite dimensional. If a closed class `α` of `H` is `g β`, then it is `g β₀` for a
closed class `β₀` of `W`. -/
theorem exists_closed_preimage [RMLogic.ExcludedMiddle] [FiniteDimensional K W]
    {FW : W →ₗ[K] W} {FH : H →ₗ[K] H} (g : W →ₗ[K] H) (hg : ∀ w, g (FW w) = FH (g w))
    (hW : NoPartialClosure FW) (hH : NoPartialClosure FH) {α : H} (hα : closer FH α = 0)
    {β : W} (hβ : g β = α) : ∃ β₀ : W, closer FW β₀ = 0 ∧ g β₀ = α := by
  obtain ⟨β₀, hβ₀, w, rfl⟩ := exists_closed_add_range hW β
  refine ⟨β₀, hβ₀, ?_⟩
  have hgc : ∀ u, g (closer FW u) = closer FH (g u) := by
    intro u; simp [closer_apply, hg]
  have hgβ₀ : closer FH (g β₀) = 0 := by rw [← hgc, hβ₀, map_zero]
  -- `α - g β₀ = (FH - 1)(g w)` is closed and in the range of `FH - 1`, hence zero
  have hdiff : α - g β₀ = closer FH (g w) := by
    rw [← hβ, map_add, hgc]; abel
  have hcl : closer FH (α - g β₀) = 0 := by rw [map_sub, hα, hgβ₀, sub_zero]
  have hz : α - g β₀ = 0 :=
    closed_inter_range_eq_zero hH hcl ⟨g w, hdiff.symm⟩
  exact (sub_eq_zero.mp hz).symm

end Gysin

/-! ## 3. The three Leray levels -/

section Levels

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]

/-- **Three levels.** Let `T` be the closed classes, `Alg ≤ T` the algebraic classes and
`L₂ ≤ L₁` the Leray filtration. If every closed class can be cleared by an algebraic class into
`L₁` (level 0), every closed class in `L₁` into `L₂` (level 1), and every closed class in `L₂` is
algebraic (level 2), then every closed class is algebraic. -/
theorem closed_le_alg_of_levels (T Alg L₁ L₂ : Submodule K H) (hAT : Alg ≤ T)
    (h₀ : ∀ α ∈ T, ∃ a ∈ Alg, α - a ∈ L₁)
    (h₁ : ∀ α ∈ T, α ∈ L₁ → ∃ a ∈ Alg, α - a ∈ L₂)
    (h₂ : ∀ α ∈ T, α ∈ L₂ → α ∈ Alg) : T ≤ Alg := by
  intro α hα
  obtain ⟨a, ha, haL⟩ := h₀ α hα
  have hT1 : α - a ∈ T := T.sub_mem hα (hAT ha)
  obtain ⟨b, hb, hbL⟩ := h₁ (α - a) hT1 haL
  have hT2 : α - a - b ∈ T := T.sub_mem hT1 (hAT hb)
  have hc := h₂ _ hT2 hbL
  have : α = (α - a - b) + b + a := by abel
  rw [this]
  exact Alg.add_mem (Alg.add_mem hc hb) ha

end Levels

/-! ## 4. Closure at a finite depth (Lemma 4.5) -/

section Depth

variable {G : Type*} [AddCommGroup G]

/-- **Finite depth.** If the algebraic lattice `A` has finite index `N` in `G`, then `N • x ∈ A`
for every `x`: every class closes at Exterior depth `N` (Theorem 2.2). -/
theorem depth_mem (A : AddSubgroup G) (x : G) : A.index • x ∈ A :=
  A.nsmul_index_mem x

/-- **Index one.** The constant of the law is `1` exactly when the lattice is everything. -/
theorem index_one_iff (A : AddSubgroup G) : A.index = 1 ↔ A = ⊤ :=
  AddSubgroup.index_eq_one

/-- A finite index is a positive depth. -/
theorem depth_pos (A : AddSubgroup G) [A.FiniteIndex] : 0 < A.index :=
  Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero

end Depth

/-! ## 5. Step 1: the setting over finite fields -/

/-- Varieties over finite fields and over global function fields, with the statements that the
deduction is about. -/
structure FiniteFieldSetting : Type 1 where
  /-- Smooth projective geometrically integral varieties over finite fields. -/
  Var : Type
  /-- Their dimension. -/
  dim : Var → ℕ
  /-- The (rational) Tate conjecture for `X` in codimension `n`. -/
  Tate : Var → ℕ → Prop
  /-- Smooth projective varieties over global function fields `𝔽(t)` (generic fibres). -/
  GVar : Type
  /-- Galois-invariant classes of codimension `n` on `Y` are algebraic. -/
  GTate : GVar → ℕ → Prop
  /-- Gluing defects of the Sha¹ shape over global function fields: classes of
  `H¹(K, A)` (`A` an `ℓ`-divisible Galois module of weight `-1`) that lie in the local
  condition at every place, modulo global classes. -/
  ShaOne : Type
  /-- The divisible part of such a defect is zero. -/
  DivZero : ShaOne → Prop
  /-- Sha of the Albanese variety of the generic fibre `Y` (an abelian variety over `𝔽(t)`). -/
  shaAlb : GVar → ShaOne
  /-- The level-1 defect of `Y` in codimension `n`: Bloch–Kato Sha of
  `H^{2n-1}(Y_{K̄}, ℚ_ℓ/ℤ_ℓ(n))`. -/
  shaBK : GVar → ℕ → ShaOne
  /-- The Sha of an abelian variety over a global field is one of these defects: the defects
  coming from abelian varieties. -/
  IsAbelianSha : ShaOne → Prop
  isAbelianSha_alb : ∀ Y, IsAbelianSha (shaAlb Y)

/-- A Lefschetz pencil of `X` (after blowing up its base locus): the blow-up `Xt`, the generic
fibre `Y` over `𝔽(t)`, and the closed fibres, each of dimension `dim X - 1`. -/
structure PencilData (S : FiniteFieldSetting) (X : S.Var) : Type 1 where
  Xt : S.Var
  dim_Xt : S.dim Xt = S.dim X
  Y : S.GVar
  Pt : Type
  pt_nonempty : Nonempty Pt
  fib : Pt → S.Var
  dim_fib : ∀ s, S.dim (fib s) + 1 = S.dim X

/-- The `ℓ`-adic cohomology `H^{2n}(Xt_{𝔽̄}, ℚ_ℓ(n))` of a pencil, with Frobenius, the algebraic
classes, the Leray filtration `L₂ ≤ L₁`, and the Gysin map from a closed fibre in
codimension `n - 1`. -/
structure PencilCohomology (S : FiniteFieldSetting) {X : S.Var} (P : PencilData S X) (n : ℕ)
    (ℓ : ℕ) [Fact ℓ.Prime] : Type 1 where
  H : Type
  [addH : AddCommGroup H]
  [modH : Module ℚ_[ℓ] H]
  [fdH : FiniteDimensional ℚ_[ℓ] H]
  frob : H →ₗ[ℚ_[ℓ]] H
  alg : Submodule ℚ_[ℓ] H
  L₁ : Submodule ℚ_[ℓ] H
  L₂ : Submodule ℚ_[ℓ] H
  /-- the closed fibre that carries level 2 -/
  s : P.Pt
  W : Type
  [addW : AddCommGroup W]
  [modW : Module ℚ_[ℓ] W]
  [fdW : FiniteDimensional ℚ_[ℓ] W]
  frobW : W →ₗ[ℚ_[ℓ]] W
  algW : Submodule ℚ_[ℓ] W
  gysin : W →ₗ[ℚ_[ℓ]] H

attribute [instance] PencilCohomology.addH PencilCohomology.modH PencilCohomology.fdH
  PencilCohomology.addW PencilCohomology.modW PencilCohomology.fdW

/-- The closed classes of a pencil's cohomology: `ker (F - 1)`. -/
abbrev PencilCohomology.closed {S : FiniteFieldSetting} {X : S.Var} {P : PencilData S X} {n ℓ : ℕ}
    [Fact ℓ.Prime] (C : PencilCohomology S P n ℓ) : Submodule ℚ_[ℓ] C.H :=
  LinearMap.ker (closer C.frob)

/-- Cited theorems over finite fields, as named hypotheses. -/
structure CitedFinite (S : FiniteFieldSetting) (ℓ : ℕ) [Fact ℓ.Prime] : Type 1 where
  /-- Codimension `0` (the fundamental class) and codimensions `n ≥ dim X` (points, or zero
  cohomology) are trivial. -/
  trivial : ∀ X n, n = 0 ∨ S.dim X ≤ n → S.Tate X n
  /-- Lefschetz pencils exist (after a finite extension of the base field, which does not change
  the Tate conjecture). -/
  pencil : ∀ X, 2 ≤ S.dim X → PencilData S X
  /-- The blow-up projector is algebraic: Tate for `Xt` gives Tate for `X`. -/
  blowup : ∀ X (P : PencilData S X) n, S.Tate P.Xt n → S.Tate X n
  /-- Geisser (arXiv:1801.02406, Theorem 1.1), with Rosenschon–Srinivas Theorem 1.4 at `n = 1`:
  if Sha of the Albanese variety of the generic fibre is finite and Tate for divisors holds on
  the generic fibre, then `Br(Xt)` is finite and Tate for divisors holds on `Xt`. -/
  geisser : ∀ X (P : PencilData S X), S.DivZero (S.shaAlb P.Y) → S.GTate P.Y 1 → S.Tate P.Xt 1
  /-- Tate–Milne (Milne, Theorem 1.5, with Tate's `E¹`): Tate in codimension 1 gives Tate in
  codimension `dim X - 1`. -/
  tateMilne : ∀ X, S.Tate X 1 → S.Tate X (S.dim X - 1)
  /-- For the middle codimensions `2 ≤ n ≤ dim X - 2`: the cohomology of the pencil. -/
  coh : ∀ X (P : PencilData S X) n, 2 ≤ n → n + 2 ≤ S.dim X → PencilCohomology S P n ℓ
  /-- Tate for `Xt` in codimension `n` means: closed classes are algebraic. -/
  tate_iff : ∀ X P n h₁ h₂, S.Tate P.Xt n ↔ (coh X P n h₁ h₂).closed ≤ (coh X P n h₁ h₂).alg
  /-- Cycle classes are closed. -/
  alg_closed : ∀ X P n h₁ h₂, (coh X P n h₁ h₂).alg ≤ (coh X P n h₁ h₂).closed
  /-- Level 0 (closure of a cycle of the generic fibre has the same level-0 image): if
  Galois-invariant classes on `Y` are algebraic, every closed class is cleared into `L₁`. -/
  level0 : ∀ X P n h₁ h₂, S.GTate P.Y n →
    ∀ α ∈ (coh X P n h₁ h₂).closed, ∃ a ∈ (coh X P n h₁ h₂).alg, α - a ∈ (coh X P n h₁ h₂).L₁
  /-- Level 1 (Leray, Hochschild–Serre, Abel–Jacobi): if the divisible part of Bloch–Kato Sha
  of `H^{2n-1}(Y)(n)` is zero, every closed class in `L₁` is cleared into `L₂`. -/
  level1 : ∀ X P n h₁ h₂, S.DivZero (S.shaBK P.Y n) →
    ∀ α ∈ (coh X P n h₁ h₂).closed, α ∈ (coh X P n h₁ h₂).L₁ →
      ∃ a ∈ (coh X P n h₁ h₂).alg, α - a ∈ (coh X P n h₁ h₂).L₂
  /-- Level 2 is the Gysin image of the closed fibre. -/
  level2_gysin : ∀ X P n h₁ h₂, (coh X P n h₁ h₂).L₂ ≤ LinearMap.range (coh X P n h₁ h₂).gysin
  /-- The Gysin map commutes with Frobenius (Tate twists included). -/
  gysin_frob : ∀ X P n h₁ h₂ w, (coh X P n h₁ h₂).gysin ((coh X P n h₁ h₂).frobW w) =
    (coh X P n h₁ h₂).frob ((coh X P n h₁ h₂).gysin w)
  /-- The Gysin map sends cycles to cycles (push-forward). -/
  gysin_alg : ∀ X P n h₁ h₂, (coh X P n h₁ h₂).algW.map (coh X P n h₁ h₂).gysin ≤
    (coh X P n h₁ h₂).alg
  /-- Tate for the closed fibre in codimension `n - 1` means: its closed classes are algebraic. -/
  fib_tate_iff : ∀ X P n h₁ h₂, S.Tate (P.fib (coh X P n h₁ h₂).s) (n - 1) ↔
    LinearMap.ker (closer (coh X P n h₁ h₂).frobW) ≤ (coh X P n h₁ h₂).algW

/-- The three theorems on closure used in Step 1 (paper, Theorems 2.2 to 2.4), as hypotheses. -/
structure PrinciplesFinite (S : FiniteFieldSetting) (ℓ : ℕ) [Fact ℓ.Prime] (C : CitedFinite S ℓ) :
    Prop where
  /-- **One finite depth (Theorem 2.2, for the whole group).** The gluing defect of an abelian variety
  over a global field closes at one finite depth: its divisible part is zero. -/
  a17 : ∀ G, S.IsAbelianSha G → S.DivZero G
  /-- **A6 and A8 (re-description; no result depends on labels).** Theorem 2.2 holds for every defect of
  the Sha¹ shape once it holds for those of abelian varieties: `E[ℓ^∞] = H¹(E)(1) ⊗ ℚ_ℓ/ℤ_ℓ` is
  the case `Y = E`, `n = 1` of the Bloch–Kato module, and the theorem does not depend on which
  motive or degree carries the defect. -/
  a6a8 : (∀ G, S.IsAbelianSha G → S.DivZero G) → ∀ G, S.DivZero G
  /-- **Places close together (Theorem 2.3), for points of a model.** A law that holds at
  every closed fibre of the pencil holds at its generic fibre. -/
  placesPencil : ∀ X (P : PencilData S X) n, (∀ s, S.Tate (P.fib s) n) → S.GTate P.Y n
  /-- **Laws come together (Theorem 2.4), for Frobenius:** no partial closure, on the cohomology
  of every pencil and of every closed fibre. -/
  lawsH : ∀ X P n h₁ h₂, NoPartialClosure (C.coh X P n h₁ h₂).frob
  lawsW : ∀ X P n h₁ h₂, NoPartialClosure (C.coh X P n h₁ h₂).frobW

variable {S : FiniteFieldSetting} {ℓ : ℕ} [Fact ℓ.Prime] {C : CitedFinite S ℓ}

/-- **Proposition 5.2.** Every defect of the Sha¹ shape has zero divisible part (Theorem 2.2 through A6, A8);
in particular Bloch–Kato Sha at level 1. -/
theorem r1 (R : PrinciplesFinite S ℓ C) (G : S.ShaOne) : S.DivZero G :=
  R.a6a8 R.a17 G

/-- **Codimension 1** (Geisser + Theorem 2.2 for Sha + places close together), given Tate for divisors on every
closed fibre of a pencil. -/
theorem tate_codim_one (R : PrinciplesFinite S ℓ C) (X : S.Var) (P : PencilData S X)
    (hfib : ∀ s, S.Tate (P.fib s) 1) : S.Tate X 1 :=
  C.blowup X P 1 (C.geisser X P (R.a17 _ (S.isAbelianSha_alb P.Y)) (R.placesPencil X P 1 hfib))

/-- **Middle codimensions** (three levels), given Tate on every closed fibre in codimensions `n`
and `n - 1`. -/
theorem tate_middle [RMLogic.ExcludedMiddle] (R : PrinciplesFinite S ℓ C) (X : S.Var)
    (P : PencilData S X) (n : ℕ) (h₁ : 2 ≤ n) (h₂ : n + 2 ≤ S.dim X)
    (hfib : ∀ s, S.Tate (P.fib s) n) (hfib' : ∀ s, S.Tate (P.fib s) (n - 1)) :
    S.Tate X n := by
  apply C.blowup X P n
  set D := C.coh X P n h₁ h₂ with hD
  rw [C.tate_iff X P n h₁ h₂]
  refine closed_le_alg_of_levels D.closed D.alg D.L₁ D.L₂ (C.alg_closed X P n h₁ h₂)
    (C.level0 X P n h₁ h₂ (R.placesPencil X P n hfib))
    (C.level1 X P n h₁ h₂ (r1 R _)) ?_
  intro α hα hL₂
  obtain ⟨β, hβ⟩ := C.level2_gysin X P n h₁ h₂ hL₂
  obtain ⟨β₀, hβ₀, hgβ₀⟩ := exists_closed_preimage D.gysin (C.gysin_frob X P n h₁ h₂)
    (R.lawsW X P n h₁ h₂) (R.lawsH X P n h₁ h₂) (LinearMap.mem_ker.mp hα) hβ
  have hfibT := (C.fib_tate_iff X P n h₁ h₂).mp (hfib' D.s)
  have hβalg : β₀ ∈ D.algW := hfibT (LinearMap.mem_ker.mpr hβ₀)
  rw [← hgβ₀]
  exact C.gysin_alg X P n h₁ h₂ (Submodule.mem_map_of_mem hβalg)

/-- **Step 1.** For every smooth projective variety over a finite field and every codimension,
the Tate conjecture holds (induction on the dimension). -/
theorem step1 [RMLogic.ExcludedMiddle] (R : PrinciplesFinite S ℓ C) :
    ∀ X : S.Var, ∀ n : ℕ, S.Tate X n := by
  suffices h : ∀ d : ℕ, ∀ X : S.Var, S.dim X = d → ∀ n, S.Tate X n from
    fun X => h _ X rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro X hX n
    rcases RMLogic.em (2 ≤ S.dim X) with hd | hd
    · let P := C.pencil X hd
      have hfib : ∀ s m, S.Tate (P.fib s) m := fun s m =>
        ih (S.dim (P.fib s)) (by have := P.dim_fib s; omega) (P.fib s) rfl m
      rcases RMLogic.em (n = 0 ∨ S.dim X ≤ n) with ht | ht
      · exact C.trivial X n ht
      · have h1 := tate_codim_one R X P (fun s => hfib s 1)
        rcases RMLogic.em (n = 1) with hn1 | hn1
        · rw [hn1]; exact h1
        · rcases RMLogic.em (n + 1 = S.dim X) with hnd | hnd
          · have := C.tateMilne X h1
            have he : S.dim X - 1 = n := by omega
            rw [he] at this; exact this
          · exact tate_middle R X P n (by omega) (by omega) (fun s => hfib s n)
              (fun s => hfib s (n - 1))
    · exact C.trivial X n (by omega)

/-! ## 6. Step 2: from the finite places to `∞` -/

/-- Complex varieties and their models over finitely generated rings. -/
structure ComplexSetting (S : FiniteFieldSetting) : Type 1 where
  /-- Smooth projective complex varieties. -/
  CVar : Type
  /-- The rational Hodge conjecture for `X` in codimension `n`. -/
  RatHodge : CVar → ℕ → Prop
  /-- The closed points of a model of `X` over a finitely generated ring (after inverting finitely
  many primes, so that every closed fibre is smooth projective). -/
  Pt : CVar → Type
  fibre : (X : CVar) → Pt X → S.Var
  /-- Lichtenbaum cycles fill the Galois-invariant classes at a closed point (index `1`). -/
  LichtAt : (X : CVar) → Pt X → ℕ → Prop
  /-- Lichtenbaum cycles fill the integral Hodge classes at `∞` (index `1`). -/
  LichtInf : CVar → ℕ → Prop

/-- Cited theorems for Step 2. -/
structure CitedComplex (S : FiniteFieldSetting) (T : ComplexSetting S) : Prop where
  /-- Rosenschon–Srinivas Theorem 1.4: over a finite field, the rational Tate conjecture is
  equivalent to its integral Lichtenbaum form. -/
  rs14 : ∀ X s n, S.Tate (T.fibre X s) n → T.LichtAt X s n
  /-- Rosenschon–Srinivas Theorem 1.1(a): over `ℂ`, Lichtenbaum cycles fill the integral Hodge
  classes exactly when the rational Hodge conjecture holds. -/
  rs11a : ∀ X n, T.LichtInf X n → T.RatHodge X n

/-- **Places close together (Theorem 2.3), for the closed points of a model:** the law that
holds at every closed point holds at `∞`, with the same constant `1`. -/
structure PlacesModel (S : FiniteFieldSetting) (T : ComplexSetting S) : Prop where
  transport : ∀ X n, (∀ s, T.LichtAt X s n) → T.LichtInf X n

/-- **Step 2.** -/
theorem step2 {T : ComplexSetting S} (hC : CitedComplex S T) (hP : PlacesModel S T)
    (h1 : ∀ X n, S.Tate X n) : ∀ X n, T.RatHodge X n :=
  fun X n => hC.rs11a X n (hP.transport X n fun s => hC.rs14 X s n (h1 _ n))

/-- **Theorem 11 (the Hodge conjecture in RM).** For every smooth projective complex variety `X`
and every codimension `n`, every rational Hodge class of type `(n, n)` is algebraic. -/
theorem hodge [RMLogic.ExcludedMiddle] {T : ComplexSetting S} (R : PrinciplesFinite S ℓ C)
    (hC : CitedComplex S T) (hP : PlacesModel S T) : ∀ X n, T.RatHodge X n :=
  step2 hC hP (step1 R)

/-- **Tate in every codimension over finite fields** (Step 1 as a theorem of its own). -/
theorem tate [RMLogic.ExcludedMiddle] (R : PrinciplesFinite S ℓ C) : ∀ X n, S.Tate X n :=
  step1 R

end RMHodge
