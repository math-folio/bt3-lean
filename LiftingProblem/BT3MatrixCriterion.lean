module

public import LiftingProblem.BT3Action

/-! # From a finite rational matrix test to the full BT3 count for A -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Module LinearMap Cardinal Polynomial Marked TensorProduct
universe u
variable {k A K n J ι : Type u} [Field k] [Ring A] [Algebra k A]
  [Field K] [Algebra k K] [Fintype n] [DecidableEq n] [Fintype J]

theorem descend (μ : A →ₐ[k] Matrix n n K) (b : Basis J k A)
    (R : Subalgebra k K) (h : ∀ r i j, μ (b r) i j ∈ R) :
    ∃ ν : A →ₐ[k] Matrix n n R, ∀ a i j, (ν a i j).val = μ a i j :=
  have mem : ∀ a i j, μ a i j ∈ R := fun a i j ↦
    have e := congrArg (fun x ↦ μ x i j) (b.sum_equivFun a)
    e ▸ (show μ (∑ l, b.equivFun a l • b l) i j ∈ R from by
      simp only [map_sum,Matrix.sum_apply,map_smul,Matrix.smul_apply]
      exact R.sum_mem fun l _ ↦ R.smul_mem (h l i j) _)
  let v := fun a ↦ Matrix.of fun i j ↦ (⟨μ a i j,mem a i j⟩ : R)
  let φ : Matrix n n R →ₐ[k] Matrix n n K := R.val.mapMatrix
  have hi : Function.Injective φ := Matrix.map_injective (f := R.val) Subtype.val_injective
  have eq : ∀ a, φ (v a) = μ a := fun _ ↦ rfl
  ⟨{ toFun := v
     map_zero' := hi ((eq 0).trans ((map_zero μ).trans (map_zero φ).symm))
     map_one' := hi ((eq 1).trans ((map_one μ).trans (map_one φ).symm))
     map_add' := fun a b ↦ hi (by rw [eq,map_add,map_add,eq,eq])
     map_mul' := fun a b ↦ hi (by rw [eq,map_mul,map_mul,eq,eq])
     commutes' := fun c ↦ hi ((eq _).trans ((μ.commutes c).trans (φ.commutes c).symm)) },
    fun _ _ _ ↦ rfl⟩

def lower (lev : n → ℕ) (i _ : n) : Prop := lev i = 0

def forbidden (lev : n → ℕ) (i j : n) : Prop :=
  lev i ≠ 0 ∧ lev j ≠ 0 ∧ lev i ≤ lev j

/-- All hypotheses of this finite test are on ordinary finite matrices.
Level zero consists of the rows outside W. Positive levels are ordered
by the radical filtration of W. -/
structure TestData (k A n J : Type u) [Field k] [Ring A] [Algebra k A]
    [Fintype n] [DecidableEq n] [Fintype J] where
  b : Basis J k A
  μ : A →ₐ[k] Matrix n n (RatFunc k)
  lev : n → ℕ
  row : n
  bottom : lev row = 0
  W : J → n → n → k
  const : ∀ r i l, lev l ≠ 0 → μ (b r) i l = algebraMap k (RatFunc k) (W r i l)
  s : k[X]
  nonzero : s ≠ 0
  B : J → n → n → k[X]
  clear : Clears s B RatFunc.X (fun r ↦ μ (b r))
  control : LocalRows lev (fun r ↦ μ (b r))
  mixed : Implication s B (fun r i j ↦ μ (b r) i j) (fun _ _ ↦ False) (lower lev)
  top : Implication s B W (lower lev) (forbidden lev)

namespace TestData

variable (D : TestData k A n J)
  {L : Type u} [AddCommGroup L] [Module k L] {P : Fin 5 → Submodule k L}
  (b : Basis ι k L)

theorem realize [Infinite ι] (hp : ScalarRigid P) :
    ∃ (C : Chart k (RatFunc k) (Fin 5)) (ν : A →ₐ[k] Matrix n n C.R),
      (C.D none).FG ∧
      (∀ f F, Respects F (action C P b f) (fun r ↦ ν (D.b r)) → IsIdempotentElem F →
        F = 0 ∨ 1-F = 0) ∧
      (∀ f g, f ≠ g → ∀ F,
        Intertwines (k := k) (U := ↥(space C P b f)) (V := ↥(space C P b g))
          (fun r ↦ ν (D.b r)) (action C P b f) (action C P b g) F →
        ∀ j, F D.row j = 0) :=
  let ⟨d,hd,hdown⟩ := D.top.uniform
  let ⟨p,np,hmix⟩ := D.mixed.uniform
  let t := (RatFunc.X : RatFunc k)
  let q : (RatFunc k)[X] := p * (X - Polynomial.C t)
  have nq : q ≠ 0 := mul_ne_zero np (X_sub_C_ne_zero _)
  have eq : aeval t q = 0 := by simp [q]
  let v := fun z : J × n × n ↦ D.μ (D.b z.1) z.2.1 z.2.2
  let S := insert (aeval t d)⁻¹ (Set.range v)
  let ⟨C,same,inc,fg,rig⟩ := polynomial_family q nq eq S ((Set.finite_range v).insert _)
  let ⟨ν,hν⟩ := descend D.μ D.b C.R (fun r i j ↦
    inc (Set.mem_insert_of_mem _ ⟨(r,i,j),rfl⟩))
  let M := fun r ↦ ν (D.b r)
  let a : C.R := ⟨C.t,C.ht⟩
  have hc : Clears D.s D.B a M := fun r i j ↦
    Subtype.ext (show C.R.val (aeval a (D.B r i j)) = (M r i j).val * C.R.val (aeval a D.s) from
      (aeval_algHom_apply C.R.val a _).symm.trans (by
        change aeval C.t _ = (ν (D.b r) i j).val * C.R.val (aeval a D.s)
        rw [hν,← aeval_algHom_apply, show C.R.val a = C.t from rfl,same]
        exact D.clear r i j))
  have const : ∀ r i l, D.lev l ≠ 0 → M r i l = algebraMap k C.R (D.W r i l) :=
    fun r i l h ↦ Subtype.ext ((hν _ _ _).trans (D.const _ _ _ h))
  have loc : LocalRows D.lev (fun r ↦ (M r).map (algebraMap C.R (RatFunc k))) :=
    have he : (fun r ↦ (M r).map (algebraMap C.R (RatFunc k))) =
        fun r ↦ D.μ (D.b r) := _root_.funext fun r ↦ Matrix.ext fun _ _ ↦ hν _ _ _
    he.symm ▸ D.control
  have nd : aeval C.t d ≠ 0 := by
    rw [same]
    exact (map_ne_zero_iff _ (transcendental_iff_injective.mp RatFunc.transcendental_X)).mpr hd
  have inv : (aeval C.t d)⁻¹ ∈ C.R := by rw [same]; exact inc (Set.mem_insert _ _)
  have entries : ∀ f g, ∀ F : n → n → space C P b f →ₗ[k] space C P b g,
      Intertwines (k := k) (U := ↥(space C P b f)) (V := ↥(space C P b g))
        M (action C P b f) (action C P b g) F →
      ∀ i, D.lev i = 0 → ∀ j, Killed q (F i j) :=
    fun f g F hf i hi j ↦
      have hu : Uniform D.s D.B (fun r i j ↦ D.μ (D.b r) i j) (fun _ _ ↦ False)
          (lower D.lev) p := hmix
      have hz := hu.marked hc (fun _ _ _ ↦ hν _ _ _) hf i j hi
      have hdiv := divides (k := k) (V := ↥(space C P b f))
        (H := RatFunc k ⊗[k] (L × L)) (m := (space C P b g).subtype.comp (F i j))
        (T := shiftOp C P b f) (show p ∣ q from dvd_mul_right _ _)
      hdiv hz
  ⟨C,ν,fg,fun f F hf idem ↦
    have hu : Uniform D.s D.B D.W (lower D.lev) (forbidden D.lev) d := hdown
    have sur : Function.Surjective (aeval (shiftOp C P b f) d) := shift_surjective d nd inv
    trivial_projection M (K := RatFunc k) (fun _ _ e ↦ Subtype.ext e)
      (action_faithful C P b f) (fun r i l h ↦ ⟨_,const r i l h⟩) loc
      (fun _ h hz i j hi hj hij ↦ hu.top D.lev hc const sur h hz i j ⟨hi,hj,hij⟩)
      hf idem (fun i hi j ↦
        let ⟨c,he⟩ := (rig hp _ (entries f f F hf.intertwines i hi j)).2
        ⟨c,LinearMap.ext fun x ↦ Subtype.ext (he x)⟩),
    fun f g h F hf j ↦ (rig hp _ (entries f g F hf _ D.bottom j)).1 h⟩

theorem maximum_of_marks (b : Basis ι k L) [Module.Finite k A] [Infinite ι] (hp : ScalarRigid P)
    (D : TestData k A n J) : Triple.Maximum k A ι :=
  let ⟨C,ν,fg,triv,zero⟩ := D.realize b hp
  let Y := fun f ↦ space C P b f
  letI : ∀ f, Nontrivial (Y f) := fun f ↦
    let z := (b (Classical.arbitrary ι), (0 : L))
    ⟨constants C P b f z, constants C P b f 0, fun e ↦
      b.ne_zero _ (congrArg Prod.fst (constants_injective C P b f e))⟩
  maximum_from_actions ν D.b D.row (fun f ↦ Y f) (action C P b)
    (fun f ↦ space_rank C P b f fg) triv zero

theorem maximum [Module.Finite k A] (ι : Type u) [Infinite ι]
    (D : TestData k A n J) : Triple.Maximum k A ι :=
  let ⟨_,hp⟩ := Triple.five k ι
  maximum_of_marks Finsupp.basisSingleOne hp D

end TestData
end LiftingProblem.BT3.Block
