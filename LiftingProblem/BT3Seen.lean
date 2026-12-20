module
public import LiftingProblem.BT3OnePoint

/-! # A5. Starting with no tests and recovering the full diagram -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}

theorem empty_indec (a : AtomicOn ∅ F) : Indecomposable A X.V := by
  refine ⟨a.1,fun P Q e ↦ ?_⟩
  let p := P.projection Q e
  have id : p.comp p = p := LinearMap.ext fun x ↦
    Submodule.projection_apply_left e ⟨p x,(Submodule.range_projection e).le (mem_range_self p x)⟩
  rcases a.2 p (fun _ h ↦ h.elim) id with z | z
  · exact Or.inl ((Submodule.range_projection e).symm.trans (range_eq_bot.mpr z))
  · exact Or.inr (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot _).mpr
      ((DFunLike.congr_fun z x).symm.trans (Submodule.projection_apply_right e ⟨x,hx⟩)))

theorem empty_finite (fin : ¬ InfiniteType C) (W : Set (Obj k A)) : FiniteOn C W ∅ := by
  intro X m F a
  by_contra bad
  exact fin ⟨X,m,fun i ↦ empty_indec (a i),fun i j n ⟨e⟩ ↦
    bad ⟨i,j,n,e,fun _ h ↦ h.elim,fun _ h ↦ h.elim⟩⟩

theorem seen_all (w : Wide W)
    (know : ∀ R ∈ W, Indecomposable A R.V → ∃ S ∈ B, Nonempty (R.V ≃ₗ[A] S.V))
    (l : B ⊆ W) (a : Seen B F G u) : Preserves F G u := by
  intro T m
  induction T using WellFounded.induction (measure (fun Z : Obj k A ↦ Z.dim)).wf with
  | h T ih =>
    intro c hc
    rcases subsingleton_or_nontrivial T.V with z | n
    · have eq : Obj.push T X Y u c = 0 := Subtype.ext (LinearMap.ext fun r ↦ LinearMap.ext fun x ↦ by
        rw [Subsingleton.elim x 0,map_zero,map_zero])
      exact eq.symm ▸ (G.spaces T).zero_mem
    by_cases b : Indecomposable A T.V
    · obtain ⟨S,d,⟨e⟩⟩ := know T m b
      have g := G.pull m (l d) e.toLinearMap _ (a S d _ (F.pull (l d) m e.symm.toLinearMap c hc))
      have eq : Obj.pull S T Y e.toLinearMap (Obj.push S X Y u (Obj.pull T S X e.symm.toLinearMap c))
          = Obj.push T X Y u c := Subtype.ext (LinearMap.ext fun r ↦ LinearMap.ext fun x ↦
        congrArg u (congrArg (c.val r) (e.symm_apply_apply x)))
      exact eq ▸ g
    have ex : ∃ I J : Submodule A T.V, IsCompl I J ∧ I ≠ ⊥ ∧ J ≠ ⊥ :=
      Classical.byContradiction fun bad ↦ b ⟨n,fun I J d ↦
        or_iff_not_imp_left.mpr fun a ↦ Classical.byContradiction fun b ↦ bad ⟨I,J,d,a,b⟩⟩
    obtain ⟨I,J,d,p,q⟩ := ex
    have i := summand w m d
    have j := summand w m d.symm
    have l1 : (T.sub I).dim < T.dim := smaller (k := k) d q
    have l2 : (T.sub J).dim < T.dim := smaller (k := k) d.symm p
    let e := (I.prodEquivOfIsCompl J d).symm
    let r := (LinearMap.fst A I J).comp e.toLinearMap
    let s := (LinearMap.snd A I J).comp e.toLinearMap
    have h1 := G.pull m i r _ (ih _ l1 i _ (F.pull i m I.subtype _ hc))
    have h2 := G.pull m j s _ (ih _ l2 j _ (F.pull j m J.subtype _ hc))
    let f := Obj.push T X Y u c
    have eq : Obj.pull (T.sub I) T Y r (Obj.pull T (T.sub I) Y I.subtype f) +
        Obj.pull (T.sub J) T Y s (Obj.pull T (T.sub J) Y J.subtype f) = f :=
      Subtype.ext (LinearMap.ext fun r' ↦ LinearMap.ext fun x ↦
        (map_add (f.val r') (r x).val (s x).val).symm.trans
          (congrArg (f.val r') (e.symm_apply_apply x)))
    exact (congrArg (fun z ↦ z ∈ G.spaces T) eq).mp ((G.spaces T).add_mem h1 h2)

end Extension
end LiftingProblem.BT3.FinitePart
