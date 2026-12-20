module

public import LiftingProblem.BT3ConstantSplit

/-! # H. A local summand of an extended tuple descends -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Matrix Module Block
universe u
variable {k K J m n l r : Type u} [Field k] [Field K] [Algebra k K]
    [Fintype m] [Fintype n] [Fintype l] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq l] [DecidableEq r]


/-- A simultaneous change of basis over K exhibiting the given tuple
as the extension of a tuple over k. -/
def ConstantTuple (k : Type u) [Field k] [Algebra k K] (M : J → Matrix n n K) : Prop :=
  ∃ (P : Matrix n n K) (C : J → Matrix n n k), IsUnit P ∧
    ∀ j, M j * P = P * (C j).map (algebraMap k K)

omit [DecidableEq m] in
theorem constant_of_bijective {M : J → Matrix n n K} (C : J → Matrix m m k)
    {P : Matrix n m K} (bij : Function.Bijective P.mulVec)
    (hom : ∀ j, M j * P = P * (C j).map (algebraMap k K)) :
    ConstantTuple k M := by
  classical
  let e : n ≃ m := Fintype.equivOfCardEq ((finrank_pi K).symm.trans
    ((LinearEquiv.ofBijective P.mulVecLin bij).symm.finrank_eq.trans (finrank_pi K)))
  obtain ⟨T,pt,_⟩ := matrix_inverse bij
  have u : IsUnit (P.submatrix id e) := isUnit_iff_exists_inv.mpr
    ⟨T.submatrix e id,by rw [Matrix.submatrix_mul_equiv,pt,Matrix.submatrix_id_id]⟩
  exact ⟨P.submatrix id e,fun j ↦ (C j).submatrix e e,u,fun j ↦
    (congrArg (fun D ↦ D.submatrix id e) (hom j)).trans
      (Matrix.submatrix_mul_equiv P ((C j).map (algebraMap k K)) id e e).symm⟩

omit [DecidableEq m] in
theorem retract_of_unit {M : J → Matrix n n K} {B : J → Matrix m m K}
    (P : Matrix m n K) (Q : Matrix n m K)
    (hp : ∀ j, P * M j = B j * P) (hq : ∀ j, Q * B j = M j * Q)
    (unit : IsUnit (Q * P)) : retract M B :=
  have comm (j : J) : Q * P * M j = M j * (Q * P) := by
    rw [Matrix.mul_assoc,hp,← Matrix.mul_assoc,hq,Matrix.mul_assoc]
  let T := (↑unit.unit⁻¹ : Matrix n n K)
  ⟨P,T * Q,by rw [Matrix.mul_assoc]; exact unit.unit.inv_mul,hp,
    fun j ↦ by rw [Matrix.mul_assoc,hq,← Matrix.mul_assoc,
      show T * M j = M j * T from inv_commutes unit _ (comm j),Matrix.mul_assoc]⟩


omit [DecidableEq m] [DecidableEq l] in
theorem split_retract {M : J → Matrix n n K} {N : J → Matrix r r K}
    (loc : LocalTuple M) (h : retract M N)
    (B : J → Matrix m m K) (C : J → Matrix l l K)
    (P : Matrix r m K) (Q : Matrix m r K) (R : Matrix r l K) (S : Matrix l r K)
    (sum : P * Q + R * S = 1)
    (hp : ∀ j, P * B j = N j * P) (hq : ∀ j, Q * N j = B j * Q)
    (hr : ∀ j, R * C j = N j * R) (hs : ∀ j, S * N j = C j * S) :
    retract M B ∨ retract M C :=
  let ⟨U,V,vu,hu,hv⟩ := h
  have i (j : J) : Q * U * M j = B j * (Q * U) := by
    rw [Matrix.mul_assoc,hu,← Matrix.mul_assoc,hq,Matrix.mul_assoc]
  have p (j : J) : V * P * B j = M j * (V * P) := by
    rw [Matrix.mul_assoc,hp,← Matrix.mul_assoc,hv,Matrix.mul_assoc]
  have endo (j : J) : V * P * (Q * U) * M j = M j * (V * P * (Q * U)) := by
    rw [Matrix.mul_assoc,i,← Matrix.mul_assoc,p,Matrix.mul_assoc]
  have one : V * P * (Q * U) + V * R * (S * U) = 1 :=
    calc
      _ = V * (P * Q + R * S) * U := by
        simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
      _ = 1 := by rw [sum,Matrix.mul_one,vu]
  (em (IsUnit (V * P * (Q * U)))).imp
    (retract_of_unit _ _ i p)
    (fun hn ↦ retract_of_unit (S * U) (V * R)
      (fun j ↦ by rw [Matrix.mul_assoc,hu,← Matrix.mul_assoc,hs,Matrix.mul_assoc])
      (fun j ↦ by rw [Matrix.mul_assoc,hr,← Matrix.mul_assoc,hv,Matrix.mul_assoc])
      ((sub_eq_of_eq_add' one.symm) ▸ (loc _ endo hn).isUnit_one_sub))

theorem Pieces.retract_or {M : J → Matrix n n K} {N : J → Matrix r r k}
    {B : J → Matrix m m k} {C : J → Matrix l l k}
    (D : Pieces N B C) (loc : LocalTuple M)
    (h : retract M (fun j ↦ (N j).map (algebraMap k K))) :
    retract M (fun j ↦ (B j).map (algebraMap k K)) ∨
      retract M (fun j ↦ (C j).map (algebraMap k K)) :=
  let f := algebraMap k K
  split_retract loc h _ _ (D.P.map f) (D.Q.map f) (D.R.map f) (D.S.map f)
    (by rw [← Matrix.map_mul,← Matrix.map_mul,← Matrix.map_add f (_root_.map_add f),
      D.sum,Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)])
    (fun j ↦ by rw [← Matrix.map_mul,D.hp,Matrix.map_mul])
    (fun j ↦ by rw [← Matrix.map_mul,D.hq,Matrix.map_mul])
    (fun j ↦ by rw [← Matrix.map_mul,D.hr,Matrix.map_mul])
    (fun j ↦ by rw [← Matrix.map_mul,D.hs,Matrix.map_mul])

theorem constant_of_local_target {M : J → Matrix n n K} (C : J → Matrix m m k)
    (loc : LocalTuple (fun j ↦ (C j).map (algebraMap k K)))
    (h : retract M (fun j ↦ (C j).map (algebraMap k K))) : ConstantTuple k M :=
  let ⟨P,Q,qp,hp,hq⟩ := h
  let N := fun j ↦ (C j).map (algebraMap k K)
  have comm (j : J) : P * Q * N j = N j * (P * Q) := by
    rw [Matrix.mul_assoc,hq,← Matrix.mul_assoc,hp,Matrix.mul_assoc]
  have idem : IsIdempotentElem (P * Q) :=
    show P * Q * (P * Q) = P * Q by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,qp,Matrix.one_mul]
  (em (IsUnit (P * Q))).elim (fun u ↦
    have pq : P * Q = 1 := u.mul_left_cancel (idem.eq.trans (Matrix.mul_one _).symm)
    have bij : Function.Bijective Q.mulVec :=
      ⟨fun a b e ↦ by
          simpa only [mulVec_mulVec,pq,one_mulVec] using congrArg P.mulVec e,
        fun a ↦ ⟨P *ᵥ a,by rw [mulVec_mulVec,qp,one_mulVec]⟩⟩
    constant_of_bijective C bij (fun j ↦ (hq j).symm))
    (fun hn ↦
      have z := idem.eq_zero_of_isNilpotent (loc _ comm hn)
      have oz : (1 : Matrix n n K) = 0 :=
        calc
          _ = (Q * P) * (Q * P) := by rw [qp,Matrix.one_mul]
          _ = 0 := by
            rw [Matrix.mul_assoc,← Matrix.mul_assoc P,z,Matrix.zero_mul,Matrix.mul_zero]
      ⟨1,fun _ ↦ 0,isUnit_one,fun _ ↦ by rw [oz,Matrix.mul_zero,Matrix.zero_mul]⟩)

omit [DecidableEq m] in
theorem constant_of_local {M : J → Matrix n n K} (pres : PreservesLocal k K)
    (loc : LocalTuple M) (C : J → Matrix m m k)
    (h : retract M (fun j ↦ (C j).map (algebraMap k K))) : ConstantTuple k M := by
  classical
  let p := fun d ↦ ∀ (r : Type u) [Fintype r], Fintype.card r = d →
    ∀ B : J → Matrix r r k,
      retract M (fun j ↦ (B j).map (algebraMap k K)) → ConstantTuple k M
  have all (d : ℕ) : p d :=
    Nat.strongRecOn d fun _ ih r _ e B hB ↦
      (em (LocalTuple B)).elim (fun localB ↦
        constant_of_local_target B (pres J r B localB) hB) fun hn ↦
        let ⟨l,s,fl,fs,dl,ds,D,E,⟨parts⟩⟩ := split_of_not_local hn
        (parts.retract_or loc hB).elim
          (ih _ (parts.lt.trans_eq e) l rfl D)
          (ih _ (parts.lt'.trans_eq e) s rfl E)
  exact all _ m rfl C h

end LiftingProblem.BT3.Parameter
