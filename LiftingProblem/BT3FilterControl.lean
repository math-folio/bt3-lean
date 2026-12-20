module

public import LiftingProblem.BT3FilterSplit

/-! # I1. The radical image and strict lowering on its constant model -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Polynomial Matrix Module
universe u

variable {k A K m n l J : Type u} [Field k] [Ring A] [Algebra k A] [Field K] [Algebra k K]
    [Fintype m] [Fintype n] [Fintype l] [DecidableEq m] [DecidableEq n] [DecidableEq l]

theorem radLevel_proper (Z : Subalgebra k (Matrix n n k)) [Nonempty n] :
    radLevel Z 1 ≠ ⊤ :=
  fun h ↦
    have all (d : ℕ) : radLevel Z d = ⊤ :=
      Nat.rec (radLevel_zero Z) (fun i ih ↦ top_unique (h.ge.trans
        (Submodule.span_le.mpr fun _ ⟨y,hy,v,e⟩ ↦ e ▸ radLevel_next y
          (Submodule.pow_one (Ring.jacobson Z) ▸ hy) i (show v ∈ radLevel Z i by rw [ih]; exact Submodule.mem_top)))) d
    let ⟨d,hd⟩ := radLevel_ends Z
    top_ne_bot ((all d).symm.trans hd)

omit [Ring A] [Algebra k A] in
theorem radLevel_stable {M : A → Matrix n n k} (a : A) :
    radLevel (central M) 1 ≤ (radLevel (central M) 1).comap (M a).mulVecLin :=
  Submodule.span_le.mpr fun _ ⟨y,hy,v,e⟩ ↦
    Submodule.subset_span ⟨y,hy,M a *ᵥ v,by rw [← e,mulVecLin_apply,mulVec_mulVec,
      (mem_central M y.val).mp y.property,mulVec_mulVec]⟩

theorem radLevel_invariant (Z : Subalgebra k (Matrix n n k)) (z : Z) :
    radLevel Z 1 ≤ (radLevel Z 1).comap z.val.mulVecLin :=
  Submodule.span_le.mpr fun _ ⟨y,hy,v,e⟩ ↦
    Submodule.subset_span ⟨z*y,Ideal.mul_mem_left _ _ hy,v,by
      rw [← e,mulVecLin_apply,mulVec_mulVec,Subalgebra.coe_mul]⟩

theorem nonunit_image (μ : A →ₐ[k] Matrix n n (RatFunc k)) (moves : Apart μ)
    (small : SmallConstant k A (RatFunc k) (Fintype.card n))
    (F : Matrix n n (RatFunc k)) (comm : ∀ a, F * μ a = μ a * F)
    (nonunit : ¬ IsUnit F) (v : n → RatFunc k) :
    F *ᵥ v ∈ radLevel (central (⇑μ)) 1 :=
  let Z := central (⇑μ)
  let z : Z := ⟨F,(mem_central _ _).mpr comm⟩
  have hz : z ∈ Ring.jacobson Z :=
    radical_of_left_nil fun y ↦
      (IsNilpotent.map_iff (f := Z.val) Subtype.val_injective).mp
        (nil_of_apart μ moves small (y*z).val ((mem_central _ _).mp (y*z).property)
          (fun hu ↦ nonunit (isUnit_of_mul_isUnit_right (x := y.val) hu)))
  Submodule.subset_span ⟨z,by rw [Submodule.pow_one]; exact hz,v,rfl⟩


/-- If p takes values in the proper constant module, its restriction
along the inclusion is radical. Check the criterion against each
constant endomorphism, then apply the polynomial descent lemma. -/
theorem restricted_radical (μ : A →ₐ[k] Matrix n n (RatFunc k)) (moves : Apart μ)
    (small : SmallConstant k A (RatFunc k) (Fintype.card n))
    (P : Matrix n m (RatFunc k)) (C : A → Matrix m m k)
    (lt : Fintype.card m < Fintype.card n)
    (hP : ∀ a, μ a * P = P * (C a).map (algebraMap k (RatFunc k)))
    (p : Matrix m n (RatFunc k)) (hp : ∀ a, p * μ a = (C a).map (algebraMap k (RatFunc k)) * p)
    (L R : Matrix m m k) (i j : m)
    (zero : ∀ y : central C, y ∈ Ring.jacobson (central C) → (L * y.val * R) i j = 0) :
    (L.map (algebraMap k (RatFunc k)) * (p * P) * R.map (algebraMap k (RatFunc k))) i j = 0 :=
  central_radical_zero C (p * P)
    (fun a ↦ by rw [Matrix.mul_assoc,← hP,← Matrix.mul_assoc,hp,Matrix.mul_assoc])
    (fun y ↦
      let Y := y.val.map (algebraMap k (RatFunc k))
      have comm (a : A) : Y * (C a).map (algebraMap k (RatFunc k)) =
          (C a).map (algebraMap k (RatFunc k)) * Y :=
        by rw [← Matrix.map_mul,(mem_central _ _).mp y.property,Matrix.map_mul]
      have e (a : A) : P * (Y * p) * μ a = μ a * (P * (Y * p)) := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,hp,← Matrix.mul_assoc Y,comm,
          Matrix.mul_assoc,← Matrix.mul_assoc P,← hP,Matrix.mul_assoc]
      let ⟨d,hd⟩ := nil_of_apart μ moves small _ e (small_product lt _ _)
      show IsNilpotent (Y * (p * P)) from
        ⟨d+1,by rw [← Matrix.mul_assoc,pow_succ,← Matrix.mul_assoc,Matrix.mul_pow_mul,hd,
          Matrix.mul_zero,Matrix.zero_mul]⟩) L R i j zero

theorem Apart.nonempty {μ : A →ₐ[k] Matrix n n (RatFunc k)} (moves : Apart μ) : Nonempty n :=
  Classical.byContradiction fun h ↦
    letI : IsEmpty n := not_nonempty_iff.mp h
    moves 1 (fun _ ↦ Matrix.ext fun i ↦ isEmptyElim i) isUnit_one

end LiftingProblem.BT3.Block
