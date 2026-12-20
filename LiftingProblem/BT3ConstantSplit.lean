module

public import LiftingProblem.BT3ConstantRadical
public import LiftingProblem.BT3Trace

/-! # H. Splitting a finite tuple by Fitting decomposition -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Matrix Module Block
universe u
variable {k K J m n l r : Type u} [Field k] [Field K] [Algebra k K]
    [Fintype m] [Fintype n] [Fintype l] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq l] [DecidableEq r]

/-- A proper direct sum with both arrows exhibited for each summand. -/
structure Pieces (M : J → Matrix n n k) (B : J → Matrix m m k)
    (C : J → Matrix l l k) where
  P : Matrix n m k
  Q : Matrix m n k
  R : Matrix n l k
  S : Matrix l n k
  bij : Function.Bijective (columns P R).mulVec
  lt : Fintype.card m < Fintype.card n
  lt' : Fintype.card l < Fintype.card n
  qp : Q * P = 1
  sr : S * R = 1
  sum : P * Q + R * S = 1
  hp : ∀ j, P * B j = M j * P
  hq : ∀ j, Q * M j = B j * Q
  hr : ∀ j, R * C j = M j * R
  hs : ∀ j, S * M j = C j * S

omit [Fintype n] [DecidableEq m] [DecidableEq l] [DecidableEq n] in
theorem columns_product (P : Matrix n m k) (R : Matrix n l k)
    (T : Matrix (m ⊕ l) n k) :
    columns P R * T = P * T.submatrix Sum.inl id + R * T.submatrix Sum.inr id :=
  Matrix.ext fun _ _ ↦ Fintype.sum_sum_type _

omit [DecidableEq l] in
theorem projection_hom (P : Matrix n m k) (Q : Matrix m n k)
    (R : Matrix n l k) (S : Matrix l n k)
    (M : Matrix n n k) (B : Matrix m m k) (C : Matrix l l k)
    (sum : P * Q + R * S = 1) (qp : Q * P = 1) (qr : Q * R = 0)
    (hp : P * B = M * P) (hr : R * C = M * R) :
    Q * M = B * Q := by
  rw [← Matrix.mul_one (Q * M),← sum,Matrix.mul_add,
    ← Matrix.mul_assoc (Q * M),← Matrix.mul_assoc (Q * M),
    Matrix.mul_assoc Q M P,Matrix.mul_assoc Q M R,← hp,← hr,
    ← Matrix.mul_assoc Q P,← Matrix.mul_assoc Q R,qp,qr,
    Matrix.one_mul,Matrix.zero_mul,Matrix.zero_mul,add_zero]


theorem build_pieces (M : J → Matrix n n k)
    (B : J → Matrix m m k) (C : J → Matrix l l k)
    (P : Matrix n m k) (R : Matrix n l k)
    (lt : Fintype.card m < Fintype.card n) (lt' : Fintype.card l < Fintype.card n)
    (hp : ∀ j, P * B j = M j * P) (hr : ∀ j, R * C j = M j * R)
    (bij : Function.Bijective (columns P R).mulVec) : Nonempty (Pieces M B C) :=
  let ⟨T,dt,td⟩ := matrix_inverse bij
  let Q := T.submatrix Sum.inl id
  let S := T.submatrix Sum.inr id
  have sum : P * Q + R * S = 1 := (columns_product P R T).symm.trans dt
  have qp : Q * P = 1 :=
    (Matrix.submatrix_mul_equiv T (columns P R) Sum.inl (Equiv.refl n) Sum.inl).trans
      (by rw [td,Matrix.submatrix_one _ Sum.inl_injective])
  have sr : S * R = 1 :=
    (Matrix.submatrix_mul_equiv T (columns P R) Sum.inr (Equiv.refl n) Sum.inr).trans
      (by rw [td,Matrix.submatrix_one _ Sum.inr_injective])
  have qr : Q * R = 0 :=
    (Matrix.submatrix_mul_equiv T (columns P R) Sum.inl (Equiv.refl n) Sum.inr).trans
      (Matrix.ext fun _ _ ↦ by simp only [td,Matrix.submatrix_apply,Matrix.one_apply,
        reduceCtorEq,ite_false,Matrix.zero_apply])
  have sp : S * P = 0 :=
    (Matrix.submatrix_mul_equiv T (columns P R) Sum.inr (Equiv.refl n) Sum.inl).trans
      (Matrix.ext fun _ _ ↦ by simp only [td,Matrix.submatrix_apply,Matrix.one_apply,
        reduceCtorEq,ite_false,Matrix.zero_apply])
  ⟨⟨P,Q,R,S,bij,lt,lt',qp,sr,sum,hp,
    fun j ↦ projection_hom _ _ _ _ _ _ _ sum qp qr (hp j) (hr j),hr,
    fun j ↦ projection_hom _ _ _ _ _ _ _ ((add_comm _ _).trans sum) sr sp (hr j) (hp j)⟩⟩

omit [DecidableEq n] in
theorem restrict_tuple (M : J → Matrix n n k)
    (U : Submodule k (n → k)) (proper : U ≠ ⊤)
    (stable : ∀ j v, v ∈ U → M j *ᵥ v ∈ U) :
    ∃ (m : Type u) (_ : Fintype m) (P : Matrix n m k) (B : J → Matrix m m k),
      Fintype.card m < Fintype.card n ∧ Function.Injective P.mulVec ∧
      Set.range P.mulVec = ↑U ∧ ∀ j, P * B j = M j * P := by
  classical
  let b := Free.chooseBasis k U
  obtain ⟨P,inj,ran⟩ := basis_matrix U b
  have h (j : J) : ∃ B, P * B = M j * P :=
    factors_matrix inj _ fun _ ⟨v,e⟩ ↦ ran.ge (e ▸
      (mulVec_mulVec v (M j) P) ▸ stable j _ (ran.le (Set.mem_range_self v)))
  exact ⟨_,_,P,fun j ↦ (h j).choose,
    (finrank_eq_card_basis b).ge.trans_lt ((Submodule.finrank_lt proper).trans_eq (finrank_pi k)),
    inj,ran,fun j ↦ (h j).choose_spec⟩

theorem split_of_not_local {M : J → Matrix n n k} (h : ¬ LocalTuple M) :
    ∃ (m l : Type u) (_ : Fintype m) (_ : Fintype l) (_ : DecidableEq m) (_ : DecidableEq l)
      (B : J → Matrix m m k) (C : J → Matrix l l k), Nonempty (Pieces M B C) := by
  classical
  obtain ⟨F,hF⟩ := not_forall.mp h
  obtain ⟨comm,hn⟩ := not_imp.mp hF
  obtain ⟨nonunit,notnil⟩ := not_imp.mp hn
  obtain ⟨d,hd,hpos⟩ := ((toLin' F).eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_gt_atTop 0)).exists
  let G := F ^ d
  let g := toLin' G
  have hc : IsCompl g.ker g.range := by rw [show g = _ from toLin'_pow F d]; exact hd
  have eq (a : J) (v : n → k) : g (M a *ᵥ v) = M a *ᵥ g v :=
    have e : G * M a = M a * G := (show Commute F (M a) from comm a).pow_left d
    by rw [toLin'_apply,toLin'_apply,mulVec_mulVec,e,mulVec_mulVec]
  have rg : g.range ≠ ⊤ := fun hr ↦ nonunit
    (isUnit_of_mul_isUnit_right (x := F ^ (d-1)) (by
      rw [← pow_succ,Nat.sub_add_cancel hpos]
      exact mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp hr)))
  have hk : g.ker ≠ ⊤ := fun he ↦
    notnil ⟨d,toLin'.injective ((LinearMap.ker_eq_top.mp he).trans (_root_.map_zero toLin').symm)⟩
  obtain ⟨m,fm,P,B,lt,inj,ran,hP⟩ := restrict_tuple M g.ker hk
    (fun a v hv ↦ LinearMap.mem_ker.mpr (by rw [eq,LinearMap.mem_ker.mp hv,mulVec_zero]))
  obtain ⟨l,fl,R,C,lt',inj',ran',hR⟩ := restrict_tuple M g.range rg
    (fun a _ ⟨v,e⟩ ↦ ⟨_,(eq a v).trans (congrArg ((M a) *ᵥ ·) e)⟩)
  exact ⟨m,l,fm,fl,inferInstance,inferInstance,B,C,
    build_pieces M B C P R lt lt' hP hR (columns_bij hc P R inj ran inj' ran')⟩

theorem NoProjection.localTuple {M : J → Matrix n n k} (h : NoProjection M) :
    LocalTuple M :=
  Classical.byContradiction fun hn ↦
    let ⟨_,_,_,_,_,_,_,_,⟨D⟩⟩ := split_of_not_local hn
    have comm (j : J) : D.P * D.Q * M j = M j * (D.P * D.Q) := by
      rw [Matrix.mul_assoc,D.hq,← Matrix.mul_assoc,D.hp,Matrix.mul_assoc]
    have idem : IsIdempotentElem (D.P * D.Q) :=
      show D.P * D.Q * (D.P * D.Q) = _ by
        rw [Matrix.mul_assoc,← Matrix.mul_assoc D.Q,D.qp,Matrix.one_mul]
    (h _ comm idem).elim
      (fun z ↦ small_product D.lt' D.R D.S ((show D.R * D.S = 1 by
        simpa only [z,zero_add] using D.sum) ▸ isUnit_one))
      (fun o ↦ small_product D.lt D.P D.Q (o.symm ▸ isUnit_one))

def PreservesLocal (k K : Type u) [Field k] [Field K] [Algebra k K] : Prop :=
  ∀ (J n : Type u) [Fintype n] [DecidableEq n] (M : J → Matrix n n k),
    LocalTuple M → LocalTuple (fun j ↦ (M j).map (algebraMap k K))

theorem preserves_rat (k : Type u) [Field k] : PreservesLocal k (RatFunc k) :=
  fun _ _ _ _ _ h ↦ h.rational.localTuple

theorem preserves_twice (k : Type u) [Field k] : PreservesLocal k (RatFunc (RatFunc k)) :=
  fun _ _ _ _ M h ↦
    have e : (fun j ↦ (M j).map (algebraMap k (RatFunc (RatFunc k)))) =
        (fun j ↦ ((M j).map (algebraMap k (RatFunc k))).map
          (algebraMap (RatFunc k) (RatFunc (RatFunc k)))) :=
      _root_.funext fun _ ↦ Matrix.ext fun _ _ ↦
        IsScalarTower.algebraMap_apply k (RatFunc k) (RatFunc (RatFunc k)) _
    e ▸ (h.rational.localTuple.rational.localTuple)

end LiftingProblem.BT3.Parameter
