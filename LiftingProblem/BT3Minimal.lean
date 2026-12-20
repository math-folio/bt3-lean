module
public import LiftingProblem.BT3Bounded

/-! # A. Reduction to a minimal representation-infinite quotient -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

theorem layer_of_surjection (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (h : InfiniteLayer k B) : InfiniteLayer k A := by
  obtain ⟨d,X,g,m,n,t,fin,dim,_,dist⟩ := h
  let modA : ∀ i, Module A (X i) := fun i ↦ Module.compHom _ f.toRingHom
  let tower : ∀ i, IsScalarTower k A (X i) := fun i ↦
    IsScalarTower.of_algebraMap_smul fun c x ↦ by
      change f (algebraMap k A c) • x = _
      rw [AlgHom.commutes,IsScalarTower.algebraMap_smul B]
  refine layer_of_bounded ⟨d,X,g,m,modA,tower,fin,fun i ↦ (dim i).le,?_⟩
  intro i j ne e
  obtain ⟨e⟩ := e
  exact dist i j ne ⟨{ e.toAddEquiv with
    map_smul' := fun b x ↦ by
      obtain ⟨a,rfl⟩ := hf b
      exact map_smul e a x }⟩

theorem indec_simple [IsSemisimpleRing A] {X : Type u} [AddCommGroup X] [Module A X]
    (h : Indecomposable A X) : IsSimpleModule A X := by
  have : Nontrivial X := h.1
  refine (isSimpleModule_iff A X).mpr ⟨fun P ↦ ?_⟩
  obtain ⟨Q,c⟩ := exists_isCompl P
  exact (h.2 P Q c).imp_right fun e ↦ by simpa only [e,sup_bot_eq] using c.sup_eq_top

variable [Module.Finite k A]

theorem semisimple_layer [IsSemisimpleRing A] (h : RepInfinite k A) : InfiniteLayer k A := by
  obtain ⟨X,_,_,_,_,fin,ind,dist⟩ := h
  apply indec_layer (d := finrank k A) X fin _ ind dist
  intro i
  have : Nontrivial (X i) := (ind i).1
  obtain ⟨x,nx⟩ := exists_ne (0 : X i)
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := (toSpanSingleton A (X i) x).restrictScalars k)
    ((isSimpleModule_iff_toSpanSingleton_surjective.mp (indec_simple (ind i))).2 x nx)

def Minimal (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∀ (I : Ideal A) [I.IsTwoSided], I ≠ ⊥ → ¬ RepInfinite k (A ⧸ I)

theorem smaller_quotient (I : Ideal A) [I.IsTwoSided] (ne : I ≠ ⊥) :
    finrank k (A ⧸ I) < finrank k A :=
  let f := Ideal.Quotient.mkₐ k I
  have surj : Function.Surjective f.toLinearMap := Ideal.Quotient.mkₐ_surjective k I
  lt_of_le_of_ne (finrank_le_finrank_of_surjective surj) fun e ↦
    have inj := (injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) e.symm).mpr surj
    ne ((Ideal.Quotient.mkₐ_ker k I).symm.trans ((RingHom.injective_iff_ker_eq_bot _).mp inj))


omit [Algebra k A] [Module.Finite k A] in
theorem last_power [IsArtinianRing A] (h : Ring.jacobson A ≠ ⊥) :
    ∃ d : ℕ, 0 < d ∧ Ring.jacobson A ^ d ≠ ⊥ ∧ Ring.jacobson A ^ (d+1) = ⊥ := by
  classical
  obtain ⟨m,e⟩ := IsArtinianRing.isNilpotent_jacobson A
  have ex : ∃ n : ℕ, Ring.jacobson A ^ (n+1) = ⊥ :=
    ⟨m,by rw [Submodule.pow_succ,show Ring.jacobson A ^ m = ⊥ from e,Ideal.bot_mul]⟩
  have pos : 0 < Nat.find ex :=
    Nat.pos_of_ne_zero fun z ↦ h (by simpa only [z,zero_add,Submodule.pow_one] using Nat.find_spec ex)
  exact ⟨_,pos,fun bad ↦ Nat.find_min ex (Nat.sub_lt pos Nat.one_pos)
    (by rw [Nat.sub_add_cancel pos]; exact bad),Nat.find_spec ex⟩

def Last (I : Ideal A) : Prop :=
  I ≠ ⊥ ∧ I ≤ Ring.jacobson A ∧ Ring.jacobson A * I = ⊥ ∧ I * Ring.jacobson A = ⊥

omit [Algebra k A] [Module.Finite k A] in
theorem exists_last [IsArtinianRing A] (h : Ring.jacobson A ≠ ⊥) :
    ∃ (I : Ideal A) (_ : I.IsTwoSided), Last I :=
  let ⟨d,p,ne,z⟩ := last_power h
  ⟨Ring.jacobson A ^ d,inferInstance,ne,Ideal.pow_le_self p.ne',
    (Submodule.pow_succ' _ p.ne').symm.trans z,(Submodule.pow_succ _).symm.trans z⟩

def LastStep (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A], RepInfinite k A →
    Minimal k A → ∀ (I : Ideal A) [I.IsTwoSided], Last I →
    ¬ RepInfinite k (A ⧸ I) → ∃ d, BoundedFamily k A d

theorem layer_of_last (step : LastStep k) : LayerStep k := by
  let P := fun d ↦ ∀ (B : Type u) [Ring B] [Algebra k B] [Module.Finite k B],
    finrank k B = d → RepInfinite k B → InfiniteLayer k B
  have all (d : ℕ) : P d := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro B _ _ _ eq h
      by_cases m : Minimal k B
      · have : IsArtinianRing B := IsArtinianRing.of_finite k B
        by_cases j : Ring.jacobson B = ⊥
        · have : IsSemisimpleRing B := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr j
          exact semisimple_layer h
        obtain ⟨I,_,l⟩ := exists_last j
        exact layer_of_bounded (step B h m I l (m I l.1))
      · refine Classical.byContradiction fun bad ↦ m fun I _ ne hi ↦ bad ?_
        exact layer_of_surjection (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)
          (ih _ ((smaller_quotient (k := k) I ne).trans_eq eq) _ rfl hi)
  exact fun B _ _ _ ↦ all _ B rfl

end LiftingProblem.BT3.FinitePart

