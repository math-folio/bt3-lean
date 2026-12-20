module

public import LiftingProblem.BT3FilterCoordinates

/-! # I1. A minimal moving family yields the filtered matrix data -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Polynomial Matrix Module
universe u

variable {k A K m n l J : Type u} [Field k] [Ring A] [Algebra k A] [Field K] [Algebra k K]
    [Fintype m] [Fintype n] [Fintype l] [DecidableEq m] [DecidableEq n] [DecidableEq l]

def combinedLevel (l : Type u) (lev : m → ℕ) : m ⊕ l → ℕ :=
  Sum.elim lev (fun _ ↦ 0)

omit [DecidableEq l] [DecidableEq m] [Fintype l] [Fintype m] in
theorem fixed_of_first {F : Matrix (m ⊕ l) (m ⊕ l) K} {C : Matrix m m k}
    {lev : m → ℕ} (eq : firstCols F = firstRows l (C.map (algebraMap k K))) :
    ∀ i j, combinedLevel l lev j ≠ 0 → ∃ c : k, F i j = algebraMap k K c :=
  fun i j ↦ match j with
    | .inr _ => fun h ↦ (h rfl).elim
    | .inl z => fun _ ↦ match i with
      | .inl w => ⟨C w z,congrArg (fun M ↦ M (.inl w) z) eq⟩
      | .inr w => ⟨0,(congrArg (fun M ↦ M (.inr w) z) eq).trans (_root_.map_zero _).symm⟩

omit [DecidableEq l] [DecidableEq m] [Fintype l] [Fintype m] in
theorem triangular_of_first {F : Matrix (m ⊕ l) (m ⊕ l) K} {H : Matrix m m K}
    {lev : m → ℕ} (pos : ∀ i, lev i ≠ 0) (eq : firstCols F = firstRows l H) :
    ∀ i, combinedLevel l lev i = 0 → ∀ j, combinedLevel l lev j ≠ 0 → F i j = 0 :=
  fun i ↦ match i with
    | .inl w => fun e ↦ (pos w e).elim
    | .inr w => fun _ j ↦ match j with
      | .inr _ => fun h ↦ (h rfl).elim
      | .inl z => fun _ ↦ congrArg (fun M ↦ M (.inr w) z) eq

omit [DecidableEq l] [DecidableEq m] [Fintype l] [Fintype m] in
theorem empty_of_first {F : Matrix (m ⊕ l) (m ⊕ l) K} {p : Matrix m (m ⊕ l) K}
    {lev : m → ℕ} (pos : ∀ i, lev i ≠ 0) (eq : F = firstRows l p) :
    EmptyRows (combinedLevel l lev) F :=
  fun i ↦ match i with
    | .inl w => fun e ↦ (pos w e).elim
    | .inr w => fun _ j ↦ congrArg (fun M ↦ M (.inr w) j) eq

omit [DecidableEq l] [DecidableEq m] [Fintype l] [Fintype m] in
theorem lower_of_first {F : Matrix (m ⊕ l) (m ⊕ l) K} {H : Matrix m m K}
    {lev : m → ℕ} (eq : firstCols F = firstRows l H)
    (low : ∀ i j, lev i ≤ lev j → H i j = 0) :
    ∀ i j, forbidden (combinedLevel l lev) i j → F i j = 0 :=
  fun i j ↦ match i,j with
    | .inr _,_ => fun h ↦ (h.1 rfl).elim
    | _,.inr _ => fun h ↦ (h.2.1 rfl).elim
    | .inl w,.inl z => fun h ↦
      (congrArg (fun M ↦ M (.inl w) z) eq).trans (low w z h.2.2)


theorem moving_in_basis [Fintype J] (b : Basis J k A)
    (μ : A →ₐ[k] Matrix n n (RatFunc k)) (moves : Apart μ)
    (small : SmallConstant k A (RatFunc k) (Fintype.card n))
    (small₂ : SmallConstant k A (RatFunc (RatFunc k)) (Fintype.card n))
    (P : Matrix n m (RatFunc k)) (C : A → Matrix m m k)
    (lt : Fintype.card m < Fintype.card n) (ip : Function.Injective P.mulVec)
    (ran : Set.range P.mulVec = ↑(radLevel (central (⇑μ)) 1))
    (hP : ∀ a, μ a * P = P * (C a).map (algebraMap k (RatFunc k)))
    (L R : Matrix m m k) (lev : m → ℕ) (rl : R * L = 1) (pos : ∀ i, lev i ≠ 0)
    (tri : ∀ y : central C, y ∈ Ring.jacobson (central C) →
      ∀ i j, lev i ≤ lev j → (L * y.val * R) i j = 0)
    (Q : Matrix n l (RatFunc k))
    (bij : Function.Bijective (columns (P * R.map (algebraMap k (RatFunc k))) Q).mulVec) :
    Nonempty (Moving k A (m ⊕ l) J) := by
  let f := algebraMap k (RatFunc k)
  let D := columns (P * R.map f) Q
  obtain ⟨T,dt,td⟩ := matrix_inverse bij
  have eq (a : A) : μ a * D = D * (T * μ a * D) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,dt,Matrix.one_mul]
  let ν := via_matrix μ D bij.1 (fun a ↦ T * μ a * D) eq
  have e (a : A) : μ a * D = D * ν a := eq a
  have rl' : R.map f * L.map f = 1 := by
    rw [← Matrix.map_mul,rl,Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)]
  have dim : Fintype.card n = Fintype.card (m ⊕ l) :=
    (finrank_pi (ι := n) (RatFunc k)).symm.trans
      (((LinearEquiv.ofBijective D.mulVecLin bij).symm).finrank_eq.trans (finrank_pi _))
  have ex : Nonempty l := Fintype.card_pos_iff.mp (by rw [dim,Fintype.card_sum] at lt; omega)
  let w := Classical.choice ex
  have pieces (F : Matrix (m ⊕ l) (m ⊕ l) (RatFunc k)) (hom : ∀ a, F * ν a = ν a * F)
      (nonunit : ¬ IsUnit F) :
      ∃ p : Matrix m n (RatFunc k), (∀ a, p * μ a = (C a).map f * p) ∧
        D * F = P * (p * D) ∧ firstCols F = firstRows l (L.map f * (p * P) * R.map f) := by
    obtain ⟨G,hg,comm,nu⟩ := change_back dt td e hom
    obtain ⟨p,hp⟩ := factors_matrix ip G (fun _ ⟨v,ev⟩ ↦
      ran.ge (ev ▸ nonunit_image μ moves small G comm (nu nonunit) v))
    exact ⟨p,fun a ↦ left_cancel_matrix ip (by rw [← Matrix.mul_assoc,hp,comm,
      ← Matrix.mul_assoc,← hP,Matrix.mul_assoc,hp]),
      by rw [hg,← Matrix.mul_assoc,hp],
      firstCols_eq rfl bij.1 rl' hg (by rw [← Matrix.mul_assoc P,hp])⟩
  refine ⟨⟨b,ν,combinedLevel l lev,⟨.inr w,rfl⟩,?_,?_,?_,
    proper_of_small b ν (dim ▸ small₂),
    fun F hom ↦ (moves.change ν dt td e) F (on_basis b ν _ _ same_constants F hom)⟩⟩
  · exact fun r ↦ fixed_of_first (C := L * C (b r) * R) (by
      rw [Matrix.map_mul,Matrix.map_mul]
      exact firstCols_eq rfl bij.1 rl' (e _).symm (hP _))
  · intro F hom
    have h := on_basis_self b ν F hom
    obtain ⟨G,hg,comm,_⟩ := change_back dt td e h
    let z : central (⇑μ) := ⟨G,(mem_central _ _).mpr comm⟩
    obtain ⟨H,hH⟩ := factors_matrix ip (G * P) (fun _ ⟨v,ev⟩ ↦ ran.ge
      (ev ▸ (mulVec_mulVec v G P) ▸ radLevel_invariant _ z (ran.le (Set.mem_range_self v))))
    exact ⟨triangular_of_first pos (firstCols_eq rfl bij.1 rl' hg hH.symm),fun nu ↦
      let ⟨_,_,hp,_⟩ := pieces F h nu
      empty_of_first pos (firstRows_eq rfl bij.1 rl' hp)⟩
  · intro F empty hom
    obtain ⟨p,hp,_,hf⟩ := pieces F (on_basis_self b ν F hom)
      (zero_row_nonunit (i := .inr w) (fun j ↦ empty _ j rfl))
    exact lower_of_first hf fun i j hij ↦
      restricted_radical μ moves small P C lt hP p hp L R i j (fun y hy ↦ tri y hy i j hij)

/-- I1 from the minimality of a one-variable moving family. The two
smaller-dimension hypotheses concern the first and second rational
function fields. No filtered basis is part of the input. -/
theorem moving_of_minimal [Module.Finite k A]
    (μ : A →ₐ[k] Matrix n n (RatFunc k))
    (moves : ∀ F : Matrix n n (RatFunc (RatFunc k)),
      (∀ a, F * (μ a).map (second k (RatFunc k)) =
        (μ a).map (algebraMap (RatFunc k) (RatFunc (RatFunc k))) * F) → ¬ IsUnit F)
    (small : SmallConstant k A (RatFunc k) (Fintype.card n))
    (small₂ : SmallConstant k A (RatFunc (RatFunc k)) (Fintype.card n)) :
    ∃ (n J : Type u) (_ : Fintype n) (_ : DecidableEq n) (_ : Fintype J),
      Nonempty (Moving k A n J) := by
  classical
  have : Nonempty n := Apart.nonempty (μ := μ) moves
  let W := radLevel (central (⇑μ)) 1
  obtain ⟨m,fm,dm,P,C,lt,ip,ran,hP⟩ := constant_subspace μ small W (radLevel_proper _)
    (fun a _ h ↦ radLevel_stable a h)
  obtain ⟨L,R,lev,_,rl,pos,tri⟩ := radical_basis (central C)
  let f := algebraMap k (RatFunc k)
  have unit : IsUnit (R.map f) := isUnit_iff_exists_inv.mpr ⟨L.map f,by
    rw [← Matrix.map_mul,rl,Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)]⟩
  have inj : Function.Injective (P * R.map f).mulVec :=
    fun v w e ↦ mulVec_injective_iff_isUnit.mpr unit
      (ip (by rw [mulVec_mulVec,mulVec_mulVec,e]))
  have im : Set.range (P * R.map f).mulVec = ↑W :=
    Set.ext fun _ ↦ ⟨fun ⟨v,h⟩ ↦ ran.le ⟨_,(mulVec_mulVec v _ _).trans h⟩,fun h ↦
      let ⟨v,hv⟩ := ran.ge h
      let ⟨w,hw⟩ := mulVec_surjective_iff_isUnit.mpr unit v
      ⟨w,by rw [← mulVec_mulVec,hw,hv]⟩⟩
  obtain ⟨V,compl⟩ := W.exists_isCompl
  let l := Free.ChooseBasisIndex (RatFunc k) V
  obtain ⟨Q,iq,rangeQ⟩ := basis_matrix V (Free.chooseBasis (RatFunc k) V)
  have bij := columns_bij compl _ Q inj im iq rangeQ
  exact ⟨m ⊕ l,Free.ChooseBasisIndex k A,inferInstance,inferInstance,inferInstance,
    moving_in_basis (Free.chooseBasis k A) μ moves small small₂ P C lt ip ran hP
      L R lev rl pos tri Q bij⟩

end LiftingProblem.BT3.Block
