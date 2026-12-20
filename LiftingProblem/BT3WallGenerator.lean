module
public import LiftingProblem.BT3RadicalGenerator

/-! # A3. Detecting maps by the projective generator -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

def Obj.power (P : Obj k A) (n : ℕ) : Obj k A where V := Fin n → P.V

theorem Wide.sum {W : Set (Obj k A)} {X Y : Obj k A} (w : Wide W)
    (a : X ∈ W) (b : Y ∈ W) : X.sum Y ∈ W := by
  let f := LinearMap.fst A X.V Y.V
  let j := LinearMap.inr A X.V Y.V
  have i := LinearEquiv.ofInjective j (show Injective j from fun x y e ↦ congrArg Prod.snd e)
  have m : (X.sum Y).sub (ker f) ∈ W :=
    w.iso b (i.trans (LinearEquiv.ofEq _ _ (LinearMap.range_inr A X.V Y.V)))
  exact w.ext (X.sum Y) (ker f) m
    (w.iso a (f.quotKerEquivOfSurjective (fun x ↦ ⟨(x,0),rfl⟩)).symm)

theorem Wide.power {W : Set (Obj k A)} {P : Obj k A} (w : Wide W)
    (a : P ∈ W) (n : ℕ) : P.power n ∈ W := by
  induction n with
  | zero => exact w.zero _ (inferInstanceAs (Subsingleton (Fin 0 → P.V)))
  | succ n ih => exact w.iso (w.sum a ih) (Fin.consLinearEquiv A (fun _ : Fin (n+1) ↦ P.V))
variable {C D : Set (Obj k A)} {X Y S : Obj k A}
variable {P : Obj k A} {p : P.V →ₗ[A] S.V}
namespace Cover
variable (h : First C D) (s : LeastDiff D C S) (c : Cover (Wall C D) P S p)

include h s c

theorem detects (a : X ∈ Wall C D) (b : Y ∈ Wall C D) (f : X.V →ₗ[A] Y.V)
    (n : f ≠ 0) : ∃ g : P.V →ₗ[A] X.V, f.comp g ≠ 0 := by
  have m := (h.wide s).image a b f
  have nz : Nontrivial (range f) := Submodule.nontrivial_iff_ne_bot.mpr (mt range_eq_bot.mp n)
  obtain ⟨q,sur,_,_⟩ := h.wall_epi s m nz
  obtain ⟨g,eq⟩ := c.proj a c.tgt (q.comp f.rangeRestrict) (sur.comp f.surjective_rangeRestrict) p
  refine ⟨g,fun z ↦ ?_⟩
  have : Nontrivial S.V := (s.brick h.d h.c).1
  obtain ⟨y,ny⟩ := exists_ne (0 : S.V)
  obtain ⟨x,hx⟩ := c.onto y
  have e : f.rangeRestrict (g x) = 0 := Subtype.ext (DFunLike.congr_fun z x)
  exact ny (hx.symm.trans ((DFunLike.congr_fun eq x).symm.trans
    ((congrArg q e).trans (map_zero q))))

theorem ker_le [Infinite k] (no : Discrete k A) (w : X ∈ Wall C D)
    (f : P.V →ₗ[A] X.V) (u : Module.End A P.V) (n : f.comp u ≠ 0) : ker f ≤ range u := by
  let t := (range u).mkQ.comp (ker f).subtype
  by_contra l
  have ne : t ≠ 0 := fun z ↦ l (fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mp
    (DFunLike.congr_fun z (⟨x,hx⟩ : ker f)))
  obtain ⟨g,ng⟩ := detects h s c (h.wall_kernel s c.src w f) (h.wall_cokernel s c.src c.src u) t ne
  let v := (ker f).subtype.comp g
  rcases comparable_range h s c no v u with e | e
  · exact ng (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr (e (mem_range_self v x)))
  · apply n
    exact LinearMap.ext fun x ↦ mem_ker.mp (show u x ∈ ker f by
      obtain ⟨y,eq⟩ := e (mem_range_self u x)
      exact eq ▸ (show v y ∈ ker f from (g y).property))

end Cover
end LiftingProblem.BT3.FinitePart
