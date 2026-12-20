module
public import LiftingProblem.BT3ExtensionReflect

/-! # A4. One test object for all subfunctors -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension

def Retract (X Y : Obj k A) : Prop :=
  ∃ (i : X.V →ₗ[A] Y.V) (p : Y.V →ₗ[A] X.V), p.comp i = LinearMap.id

theorem Retract.trans (a : Retract X Y) (b : Retract Y Z) : Retract X Z := by
  obtain ⟨i,p,e⟩ := a
  obtain ⟨j,q,r⟩ := b
  exact ⟨j.comp i,p.comp q,LinearMap.ext fun x ↦ (congrArg p
    (DFunLike.congr_fun r (i x))).trans (DFunLike.congr_fun e x)⟩

def indecSetoid (W : Set (Obj k A)) :
    Setoid {X : Obj k A // X ∈ W ∧ Indecomposable A X.V} :=
  ⟨fun X Y ↦ Nonempty (X.val.V ≃ₗ[A] Y.val.V),
    fun _ ↦ ⟨LinearEquiv.refl A _⟩,fun ⟨e⟩ ↦ ⟨e.symm⟩,fun ⟨e⟩ ⟨g⟩ ↦ ⟨e.trans g⟩⟩

abbrev IndecTypes (W : Set (Obj k A)) := Quotient (indecSetoid W)

theorem test_object (w : Wide W) (fin : ¬ InfiniteType W) :
    ∃ G ∈ W, ∀ X ∈ W, Indecomposable A X.V → Retract X G := by
  classical
  have : Finite (IndecTypes W) := by
    apply Finite.of_not_infinite
    intro inf
    let e := Infinite.natEmbedding (IndecTypes W)
    exact fin ⟨fun i ↦ (e i).out.val,fun i ↦ (e i).out.property.1,fun i ↦ (e i).out.property.2,
      fun i j n t ↦ n (e.injective ((Quotient.out_eq _).symm.trans
        ((Quotient.sound t).trans (Quotient.out_eq _))))⟩
  let _ := Fintype.ofFinite (IndecTypes W)
  have combine (s : Finset (IndecTypes W)) : ∃ G ∈ W, ∀ i ∈ s, Retract i.out.val G := by
    induction s using Finset.induction_on with
    | empty =>
      let Z : Obj k A := { V := Fin 0 → A, fin := Module.Finite.of_surjective (0 : k →ₗ[k] (Fin 0 → A)) (fun _ ↦ ⟨0,Subsingleton.elim _ _⟩) }
      exact ⟨Z,w.zero Z (inferInstanceAs (Subsingleton (Fin 0 → A))),by simp⟩
    | insert i s _ ih =>
      obtain ⟨G,m,g⟩ := ih
      refine ⟨_,w.sum i.out.property.1 m,fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | z
      · exact ⟨LinearMap.inl _ _ _,LinearMap.fst _ _ _,rfl⟩
      · exact (g _ z).trans ⟨LinearMap.inr _ _ _,LinearMap.snd _ _ _,rfl⟩
  obtain ⟨G,m,g⟩ := combine Finset.univ
  refine ⟨G,m,fun X a b ↦ ?_⟩
  let i : IndecTypes W := Quotient.mk _ ⟨X,a,b⟩
  obtain ⟨e⟩ : Nonempty (i.out.val.V ≃ₗ[A] X.V) := Quotient.exact (Quotient.out_eq i)
  exact Retract.trans ⟨e.symm.toLinearMap,e.toLinearMap,LinearMap.ext e.apply_symm_apply⟩
    (g i (Finset.mem_univ _))

theorem summand (w : Wide W) (m : T ∈ W) {U V : Submodule A T.V} (e : IsCompl U V) :
    T.sub U ∈ W := by
  let p := U.projection V e
  have eq : range p = U := Submodule.range_projection e
  exact (congrArg (fun L ↦ T.sub L ∈ W) eq).mp (w.image m m p)

theorem test_le {G : Obj k A} (w : Wide W) (g : G ∈ W)
    (test : ∀ R ∈ W, Indecomposable A R.V → Retract R G)
    {F L : Family W X} (le : F.spaces G ≤ L.spaces G) {T : Obj k A} (m : T ∈ W) :
    F.spaces T ≤ L.spaces T := by
  intro c hc
  rcases subsingleton_or_nontrivial T.V with z | n
  · have eq : c = 0 := Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0,map_zero,map_zero])
    exact eq.symm ▸ (L.spaces T).zero_mem
  by_cases b : Indecomposable A T.V
  · obtain ⟨i,p,e⟩ := test T m b
    have h := L.pull m g i _ (le (F.pull g m p _ hc))
    have eq : Obj.pull G T X i (Obj.pull T G X p c) = c :=
      Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun x ↦
        congrArg (c.val a) (DFunLike.congr_fun e x))
    exact eq ▸ h
  have ex : ∃ U V : Submodule A T.V, IsCompl U V ∧ U ≠ ⊥ ∧ V ≠ ⊥ :=
    Classical.byContradiction fun bad ↦ b ⟨n,fun U V d ↦
      or_iff_not_imp_left.mpr fun a ↦ Classical.byContradiction fun b ↦ bad ⟨U,V,d,a,b⟩⟩
  obtain ⟨U,V,d,a,b⟩ := ex
  have u := summand w m d
  have v := summand w m d.symm
  have l : (T.sub U).dim < T.dim := smaller (k := k) d b
  have r : (T.sub V).dim < T.dim := smaller (k := k) d.symm a
  let e := (U.prodEquivOfIsCompl V d).symm
  let p := (LinearMap.fst A U V).comp e.toLinearMap
  let q := (LinearMap.snd A U V).comp e.toLinearMap
  have h1 := L.pull m u p _ (test_le w g test le u (F.pull u m U.subtype _ hc))
  have h2 := L.pull m v q _ (test_le w g test le v (F.pull v m V.subtype _ hc))
  have eq : Obj.pull (T.sub U) T X p (Obj.pull T (T.sub U) X U.subtype c) +
      Obj.pull (T.sub V) T X q (Obj.pull T (T.sub V) X V.subtype c) = c :=
    Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun x ↦
      (map_add (c.val a) (p x).val (q x).val).symm.trans
        (congrArg (c.val a) (e.symm_apply_apply x)))
  exact eq ▸ (L.spaces T).add_mem h1 h2
termination_by T.dim

end Extension
end LiftingProblem.BT3.FinitePart
