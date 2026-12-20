module
public import LiftingProblem.BT3LayerMaximum

/-! # A. Bounded families: reduction to a single indecomposable layer -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

def BoundedFamily (k A : Type u) [Field k] [Ring A] [Algebra k A] (d : ℕ) : Prop :=
  ∃ (X : ℕ → Type u) (_ : ∀ i, AddCommGroup (X i)) (_ : ∀ i, Module k (X i))
    (_ : ∀ i, Module A (X i)) (_ : ∀ i, IsScalarTower k A (X i)),
    (∀ i, Module.Finite k (X i)) ∧ (∀ i, finrank k (X i) ≤ d) ∧
    ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₗ[A] X j)

theorem infinite_fiber {T : Type*} [Finite T] (f : ℕ → T) :
    ∃ (e : ℕ ↪ ℕ) (t : T), ∀ i, f (e i) = t :=
  let ⟨t,_⟩ := Finite.exists_infinite_fiber f
  let g := Infinite.natEmbedding (f ⁻¹' {t})
  ⟨g.trans (Function.Embedding.subtype _),t,fun i ↦ (g i).property⟩

theorem homogeneous (A : Type u) [Ring A] (X : ℕ → Type u)
    [∀ i, AddCommGroup (X i)] [∀ i, Module A (X i)] :
    (∃ e : ℕ ↪ ℕ, ∀ i j, Nonempty (X (e i) ≃ₗ[A] X (e j))) ∨
    (∃ e : ℕ ↪ ℕ, ∀ i j, i ≠ j → ¬ Nonempty (X (e i) ≃ₗ[A] X (e j))) := by
  let s : Setoid ℕ := ⟨fun i j ↦ Nonempty (X i ≃ₗ[A] X j),
    fun _ ↦ ⟨LinearEquiv.refl _ _⟩,fun ⟨e⟩ ↦ ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩
  let f := Quotient.mk s
  cases finite_or_infinite (Quotient s) with
  | inl h =>
    obtain ⟨e,t,he⟩ := infinite_fiber f
    exact Or.inl ⟨e,fun i j ↦ Quotient.exact ((he i).trans (he j).symm)⟩
  | inr h =>
    let g := Infinite.natEmbedding (Quotient s)
    let e : ℕ ↪ ℕ := ⟨fun i ↦ (g i).out,fun {i j} eq ↦ g.injective
      ((Quotient.out_eq (g i)).symm.trans ((congrArg f eq).trans (Quotient.out_eq (g j))))⟩
    exact Or.inr ⟨e,fun i j ne equiv ↦ ne (g.injective
      ((Quotient.out_eq (g i)).symm.trans ((Quotient.sound (s := s) (a := e i) (b := e j) equiv).trans
        (Quotient.out_eq (g j)))))⟩


theorem smaller {X : Type u} [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
    [Module.Finite k X] {P Q : Submodule A X} (h : IsCompl P Q) (ne : Q ≠ ⊥) :
    finrank k P < finrank k X :=
  Submodule.finrank_lt (s := P.restrictScalars k) fun e ↦ ne (by
    have eq := (Submodule.restrictScalars_eq_top_iff k A X).mp e
    simpa only [eq,top_inf_eq] using h.inf_eq_bot)

theorem repeat_smaller {d : ℕ} (hn : ∀ m < d, ¬ BoundedFamily k A m)
    (X : ℕ → Type u) [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] [∀ i, Module A (X i)]
    [∀ i, IsScalarTower k A (X i)] (fin : ∀ i, Module.Finite k (X i))
    (lt : ∀ i, finrank k (X i) < d) :
    ∃ e : ℕ ↪ ℕ, ∀ i j, Nonempty (X (e i) ≃ₗ[A] X (e j)) :=
  (homogeneous A X).resolve_right fun ⟨e,he⟩ ↦ hn (d-1) (Nat.sub_lt (Nat.zero_le _ |>.trans_lt (lt 0))
    Nat.one_pos) ⟨fun i ↦ X (e i),fun _ ↦ inferInstance,fun _ ↦ inferInstance,
    fun _ ↦ inferInstance,fun _ ↦ inferInstance,fun i ↦ fin (e i),fun i ↦ Nat.le_sub_one_of_lt (lt (e i)),he⟩

theorem indec_layer {d : ℕ} (X : ℕ → Type u)
    [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] [∀ i, Module A (X i)]
    [∀ i, IsScalarTower k A (X i)] (fin : ∀ i, Module.Finite k (X i))
    (dim : ∀ i, finrank k (X i) ≤ d) (ind : ∀ i, Indecomposable A (X i))
    (dist : ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₗ[A] X j)) : InfiniteLayer k A :=
  let ⟨e,t,he⟩ := infinite_fiber (fun i ↦ (⟨finrank k (X i),Nat.lt_succ_of_le (dim i)⟩ : Fin (d+1)))
  ⟨t.val,fun i ↦ X (e i),fun _ ↦ inferInstance,fun _ ↦ inferInstance,
    fun _ ↦ inferInstance,fun _ ↦ inferInstance,fun i ↦ fin (e i),fun i ↦ congrArg Fin.val (he i),
    fun i ↦ ind (e i),fun _ _ ne ↦ dist _ _ (e.injective.ne ne)⟩


theorem layer_of_bounded (h : ∃ d, BoundedFamily k A d) : InfiniteLayer k A := by
  classical
  obtain ⟨X,_,_,_,_,fin,dim,dist⟩ := Nat.find_spec h
  have : ∀ i, Module.Finite k (X i) := fin
  obtain ⟨e,⟨a,b⟩,he⟩ := infinite_fiber
    (fun i ↦ (decide (Nontrivial (X i)),decide (Indecomposable A (X i))))
  let Y := fun i ↦ X (e i)
  have nt (i : ℕ) : decide (Nontrivial (Y i)) = a := congrArg Prod.fst (he i)
  have ind (i : ℕ) : decide (Indecomposable A (Y i)) = b := congrArg Prod.snd (he i)
  have sep (i j : ℕ) (ne : i ≠ j) : ¬ Nonempty (Y i ≃ₗ[A] Y j) :=
    dist _ _ (e.injective.ne ne)
  cases a with
  | false =>
    have : ∀ i, Subsingleton (Y i) :=
      fun i ↦ not_nontrivial_iff_subsingleton.mp (of_decide_eq_false (nt i))
    exact (sep 0 1 zero_ne_one ⟨LinearEquiv.ofSubsingleton _ _⟩).elim
  | true =>
    cases b with
    | true =>
      exact indec_layer Y (fun i ↦ fin (e i)) (fun i ↦ dim (e i))
        (fun i ↦ of_decide_eq_true (ind i)) sep
    | false =>
      have split (i : ℕ) : ∃ P Q : Submodule A (Y i), IsCompl P Q ∧ P ≠ ⊥ ∧ Q ≠ ⊥ := by
        by_contra bad
        exact of_decide_eq_false (ind i) ⟨of_decide_eq_true (nt i),fun P Q c ↦
          or_iff_not_imp_left.mpr fun p ↦ Classical.byContradiction fun q ↦ bad ⟨P,Q,c,p,q⟩⟩
      choose P Q c p q using split
      have sm (U V : ∀ i, Submodule A (Y i)) (g : ∀ i, IsCompl (U i) (V i))
          (n : ∀ i, V i ≠ ⊥) (r : ℕ ↪ ℕ) :
          ∃ f : ℕ ↪ ℕ, ∀ i j, Nonempty (U (r (f i)) ≃ₗ[A] U (r (f j))) :=
        repeat_smaller (fun _ ↦ Nat.find_min h) (fun i ↦ U (r i))
          (fun i ↦ inferInstanceAs (Module.Finite k ((U (r i)).restrictScalars k)))
          (fun i ↦ (smaller (k := k) (g (r i)) (n _)).trans_le (dim _))
      obtain ⟨f,hf⟩ := sm P Q c q (Function.Embedding.refl ℕ)
      obtain ⟨g,hg⟩ := sm Q P (fun i ↦ (c i).symm) p f
      let t := fun i ↦ (P i).prodEquivOfIsCompl (Q i) (c i)
      obtain ⟨l⟩ := hf (g 0) (g 1)
      obtain ⟨r⟩ := hg 0 1
      exact (sep _ _ (f.injective.ne (g.injective.ne zero_ne_one))
        ⟨((t _).symm.trans (l.prodCongr r)).trans (t _)⟩).elim

theorem layer_iff_bounded :
    InfiniteLayer k A ↔ ∃ d, BoundedFamily k A d :=
  ⟨fun ⟨d,X,g,m,n,t,f,r,_,a⟩ ↦ ⟨d,X,g,m,n,t,f,fun i ↦ (r i).le,a⟩,layer_of_bounded⟩

end LiftingProblem.BT3.FinitePart
