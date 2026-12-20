module

public import LiftingProblem.BT3FilterControl

/-! # I1. Change of basis and the two sets of coordinates -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Polynomial Matrix Module
universe u

variable {k A K m n l J : Type u} [Field k] [Ring A] [Algebra k A] [Field K] [Algebra k K]
    [Fintype m] [Fintype n] [Fintype l] [DecidableEq m] [DecidableEq n] [DecidableEq l]

theorem unit_change {P : Matrix n m K} {T : Matrix m n K} (h : P * T = 1)
    (h' : T * P = 1) {F : Matrix m m K} (u : IsUnit F) : IsUnit (P * F * T) :=
  let ⟨G,e⟩ := u.exists_right_inv
  isUnit_iff_exists_inv.mpr ⟨P * G * T,by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc T P,h',Matrix.one_mul,
      ← Matrix.mul_assoc F G,e,h]⟩

theorem Apart.change {μ : A →ₐ[k] Matrix n n (RatFunc k)} (moves : Apart μ)
    (ν : A →ₐ[k] Matrix m m (RatFunc k))
    {P : Matrix n m (RatFunc k)} {T : Matrix m n (RatFunc k)}
    (h : P * T = 1) (h' : T * P = 1) (e : ∀ a, μ a * P = P * ν a) : Apart ν :=
  let x := algebraMap (RatFunc k) (RatFunc (RatFunc k))
  let y := second k (RatFunc k)
  have et (a : A) : T * μ a = ν a * T := by
    rw [← Matrix.one_mul (ν a * T),← h',Matrix.mul_assoc,← Matrix.mul_assoc P,
      ← e,Matrix.mul_assoc (μ a),h,Matrix.mul_one]
  have ht (a : A) : T.map y * (μ a).map y = (ν a).map y * T.map y := by
    rw [← Matrix.map_mul,et,Matrix.map_mul]
  fun F hom u ↦
    have eq (a : A) : (P.map x * F * T.map y) * (μ a).map y =
        (μ a).map x * (P.map x * F * T.map y) := by
      rw [Matrix.mul_assoc,ht,← Matrix.mul_assoc,Matrix.mul_assoc (P.map x) F,
        hom,← Matrix.mul_assoc,← map_identity x _ _ _ (e a),Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
    let ⟨G,hG⟩ := u.exists_right_inv
    moves _ eq (isUnit_iff_exists_inv.mpr ⟨P.map y * G * T.map x,by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (T.map y),← Matrix.mul_assoc (T.map y),
        ← Matrix.map_mul,h',Matrix.map_one _ (_root_.map_zero y) (_root_.map_one y),
        Matrix.one_mul,Matrix.mul_assoc,← Matrix.mul_assoc F,hG,Matrix.one_mul,
        ← Matrix.map_mul,h,Matrix.map_one _ (_root_.map_zero x) (_root_.map_one x)]⟩)


section
variable {r : Type u}

def firstCols (F : Matrix n (m ⊕ l) K) : Matrix n m K :=
  F.submatrix id Sum.inl

def firstRows (l : Type u) (F : Matrix m r K) : Matrix (m ⊕ l) r K :=
  Matrix.of (Sum.elim (fun i ↦ F i) (fun _ _ ↦ 0))

omit [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l] in
theorem firstCols_mul (F : Matrix r n K) (G : Matrix n (m ⊕ l) K) :
    firstCols (F * G) = F * firstCols G := rfl

omit [Fintype n] [DecidableEq n] [DecidableEq m] [DecidableEq l] in
theorem columns_firstRows (P : Matrix n m K) (Q : Matrix n l K) (X : Matrix m r K) :
    columns P Q * firstRows l X = P * X :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,columns,firstRows,Matrix.of_apply,
      Sum.elim_inl,Sum.elim_inr,mul_zero,Finset.sum_const_zero,add_zero]

variable {P : Matrix n m K} {Q : Matrix n l K} {L R : Matrix m m K}
    {D : Matrix n (m ⊕ l) K}

omit [Fintype n] [DecidableEq n] [DecidableEq l] in
theorem firstRows_eq [Fintype r] (d : D = columns (P * R) Q)
    (inj : Function.Injective D.mulVec) (rl : R * L = 1)
    {F : Matrix (m ⊕ l) r K} {p : Matrix m r K} (eq : D * F = P * p) :
    F = firstRows l (L * p) :=
  left_cancel_matrix inj (eq.trans (by rw [d,columns_firstRows,Matrix.mul_assoc,
    ← Matrix.mul_assoc R,rl,Matrix.one_mul]))

omit [DecidableEq n] [DecidableEq l] in
theorem firstCols_eq (d : D = columns (P * R) Q)
    (inj : Function.Injective D.mulVec) (rl : R * L = 1)
    {F : Matrix (m ⊕ l) (m ⊕ l) K} {G : Matrix n n K} {H : Matrix m m K}
    (eq : D * F = G * D) (hp : G * P = P * H) :
    firstCols F = firstRows l (L * H * R) :=
  have e : firstCols D = P * R := d ▸ rfl
  (firstRows_eq d inj rl (F := firstCols F) (p := H * R)
    (by rw [← firstCols_mul,eq,firstCols_mul,e,← Matrix.mul_assoc,hp,Matrix.mul_assoc])).trans
      (by rw [Matrix.mul_assoc])

end

theorem change_back {μ : A →ₐ[k] Matrix n n K} {ν : A →ₐ[k] Matrix m m K}
    {D : Matrix n m K} {T : Matrix m n K}
    (dt : D * T = 1) (td : T * D = 1) (e : ∀ a, μ a * D = D * ν a)
    {F : Matrix m m K} (hom : ∀ a, F * ν a = ν a * F) :
    ∃ G : Matrix n n K, D * F = G * D ∧ (∀ a, G * μ a = μ a * G) ∧
      (¬ IsUnit F → ¬ IsUnit G) :=
  let G := D * F * T
  have eg : D * F = G * D := by rw [show G = D * F * T from rfl,Matrix.mul_assoc,td,Matrix.mul_one]
  have et (a : A) : T * μ a = ν a * T := by
    rw [← Matrix.one_mul (ν a * T),← td,Matrix.mul_assoc,← Matrix.mul_assoc D,
      ← e,Matrix.mul_assoc (μ a),dt,Matrix.mul_one]
  have eq (a : A) : G * μ a = μ a * G := by
    rw [show G = D * F * T from rfl,Matrix.mul_assoc,et,← Matrix.mul_assoc,Matrix.mul_assoc D F,
      hom,← Matrix.mul_assoc,← e,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  ⟨G,eg,eq,fun h u ↦ h ((show F = T * G * D by
    rw [Matrix.mul_assoc,← eg,← Matrix.mul_assoc,td,Matrix.one_mul]) ▸ unit_change td dt u)⟩

theorem zero_row_nonunit {F : Matrix n n K} {i : n} (e : ∀ j, F i j = 0) :
    ¬ IsUnit F :=
  fun u ↦
    let ⟨G,h⟩ := u.exists_right_inv
    have z : (F * G) i i = 0 := Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_left (e j) _
    one_ne_zero (by rwa [h,Matrix.one_apply_eq] at z)

theorem on_basis_self [Fintype J] (b : Basis J k A) (μ : A →ₐ[k] Matrix n n K)
    (F : Matrix n n K) (h : ∀ r, F * μ (b r) = μ (b r) * F) :
    ∀ a, F * μ a = μ a * F :=
  on_basis b μ (RingHom.id K) (RingHom.id K) (fun _ ↦ rfl) F h

end LiftingProblem.BT3.Block
