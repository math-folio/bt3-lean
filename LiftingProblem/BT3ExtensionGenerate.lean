module
public import LiftingProblem.BT3ExtensionTests

/-! # A4. Generating a subfunctor with a uniform dimension bound -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension

def spaceBasis {M : Type u} [AddCommGroup M] [Module k M] [Module.Finite k M]
    (L : Submodule k M) : Basis (Fin (finrank k L)) k L := finBasis k L

theorem generate [Module.Finite k A] (w : Wide W) (m : T ∈ W) (F : Family W X) :
    ∃ Y ∈ W, ∃ c ∈ F.spaces Y, Y.dim ≤ finrank k (Cycle T X) * T.dim ∧
      ∀ d ∈ F.spaces T, ∃ p : T.V →ₗ[A] Y.V, Obj.pull Y T X p c = d := by
  classical
  let n := finrank k (F.spaces T)
  let b := spaceBasis (k := k) (M := Cycle T X) (F.spaces T)
  let Y := T.power n
  let q := fun i : Fin n ↦ (LinearMap.proj i : (Fin n → T.V) →ₗ[A] T.V)
  have my := w.power m n
  let c := ∑ i : Fin n, Obj.pull T Y X (q i) (b i).val
  have mc : c ∈ F.spaces Y := Submodule.sum_mem _ (fun i _ ↦ F.pull my m _ _ (b i).property)
  refine ⟨Y,my,c,mc,?_,?_⟩
  · change finrank k (Fin n → T.V) ≤ _
    rw [Module.finrank_pi_fintype]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      Nat.mul_le_mul_right T.dim (Submodule.finrank_le (F.spaces T))
  intro d hd
  let x : F.spaces T := ⟨d,hd⟩
  let p : T.V →ₗ[A] (Fin n → T.V) :=
    LinearMap.pi fun i ↦ (b.repr x i) • (LinearMap.id : Module.End A T.V)
  refine ⟨p,Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun z ↦ ?_)⟩
  let ev : Cycle T X →ₗ[k] X.V := {
    toFun := fun l ↦ l.val a z
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  let evalY : Cycle Y X →ₗ[k] X.V := {
    toFun := fun l ↦ l.val a (p z)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  let l := ev.comp (F.spaces T).subtype
  change evalY c = l x
  have e := congrArg l (b.sum_repr x)
  rw [map_sum] at e
  refine Eq.trans ?_ e
  unfold c
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact map_smul ((b i).val.val a) (b.repr x i) z

end Extension
end LiftingProblem.BT3.FinitePart
