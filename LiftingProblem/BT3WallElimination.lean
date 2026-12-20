module
public import LiftingProblem.BT3Presentation

/-! # A3. Minimal presentations have independent images -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Presentation

theorem pivot {ι R : Type*} (r : R → R → Prop) (refl : ∀ x, r x x)
    (trans : ∀ x y z, r x y → r y z → r x z) (all : ∀ x y, r x y ∨ r y x)
    (u : ι → R) (T : Finset ι) (n : T.Nonempty) :
    ∃ i ∈ T, ∀ j ∈ T, r (u j) (u i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp at n
  | @insert a t _ ih =>
    by_cases e : t.Nonempty
    · obtain ⟨i,m,h⟩ := ih e
      rcases all (u a) (u i) with l | l
      · refine ⟨i,Finset.mem_insert_of_mem m,fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | t
        · exact l
        · exact h _ t
      · refine ⟨a,Finset.mem_insert_self _ _,fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | t
        · exact refl _
        · exact trans _ _ _ (h _ t) l
    · rw [Finset.not_nonempty_iff_eq_empty.mp e]
      exact ⟨a,by simp,fun j hj ↦ by simpa using (Finset.mem_singleton.mp hj).symm ▸ refl (u a)⟩

end Presentation
variable {C D : Set (Obj k A)} {X Y S : Obj k A}
variable {P : Obj k A} {p : P.V →ₗ[A] S.V}
namespace Cover
variable (h : First C D) (s : LeastDiff D C S) (c : Cover (Wall C D) P S p)

open Presentation
variable {n : ℕ} {f : Fin n → (P.V →ₗ[A] X.V)}
include h s c

theorem independent [Infinite k] (no : Discrete k A) (w : X ∈ Wall C D)
    (b : Best f) (u : Fin n → Module.End A P.V) (eq : ∀ x, ∑ j, f j (u j x) = 0) :
    ∀ j, (f j).comp (u j) = 0 := by
  classical
  intro j
  by_contra bad
  let T := Finset.univ.filter (fun i ↦ (f i).comp (u i) ≠ 0)
  let r := fun x y : Module.End A P.V ↦ ∃ t : Module.End A P.V, x = t.comp y
  have m : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩
  obtain ⟨i,mi,v⟩ := pivot r (fun _ ↦ ⟨LinearMap.id,rfl⟩)
    (fun _ _ _ ⟨a,ha⟩ ⟨b,hb⟩ ↦ ⟨a.comp b,by rw [ha,hb]; rfl⟩)
    (comparable h s c no) u T ⟨_,m⟩
  have ni : (f i).comp (u i) ≠ 0 := (Finset.mem_filter.mp mi).2
  have ex (l) : ∃ a : Module.End A P.V, ∀ x, f l (a (u i x)) = f l (u l x) := by
    by_cases z : (f l).comp (u l) = 0
    · exact ⟨0,fun x ↦ (map_zero _).trans (DFunLike.congr_fun z x).symm⟩
    obtain ⟨a,ha⟩ := v l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
    exact ⟨a,fun x ↦ by rw [ha]; rfl⟩
  choose a ha using ex
  let t := f i + ∑ l ∈ Finset.univ.erase i, (f l).comp (a l)
  have form (x) : t x = f i x + ∑ l ∈ Finset.univ.erase i, f l (a l x) := by
    simp only [t,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply]
  have l : range (u i) ≤ ker t := by
    rintro _ ⟨x,rfl⟩
    apply mem_ker.mpr
    simp only [form,ha,Finset.add_sum_erase _ (fun j ↦ f j (u j x)) (Finset.mem_univ i),eq]
  apply exchange f b i a t form
  exact lt_of_le_not_ge ((ker_le h s c no w (f i) (u i) ni).trans l)
    (fun e ↦ ni (range_le_ker_iff.mp (l.trans e)))

theorem component_zero [Infinite k] (no : Discrete k A) (w : X ∈ Wall C D)
    (b : Best f) (j : Fin n) : ker (total f) ≤ ker ((f j).comp
      (LinearMap.proj j : (Fin n → P.V) →ₗ[A] P.V)) := by
  let m := (f j).comp (LinearMap.proj j : (Fin n → P.V) →ₗ[A] P.V)
  let t := m.comp (ker (total f)).subtype
  have a := h.wall_kernel s ((h.wide s).power c.src n) w (total f)
  have z : t = 0 := by
    by_contra bad
    obtain ⟨g,ng⟩ := detects h s c a w t bad
    let u := fun i : Fin n ↦ (LinearMap.proj i : (Fin n → P.V) →ₗ[A] P.V).comp
      ((ker (total f)).subtype.comp g)
    exact ng (independent h s c no w b u (fun x ↦ mem_ker.mp (g x).property) j)
  exact fun x hx ↦ mem_ker.mpr (DFunLike.congr_fun z (⟨x,hx⟩ : ker (total f)))

theorem cyclic_obj [Infinite k] (no : Discrete k A) (w : X ∈ Wall C D)
    (ind : Indecomposable A X.V) : ∃ q : P.V →ₗ[A] X.V, Surjective q := by
  obtain ⟨n,f,a⟩ := present h s c w
  obtain ⟨g,b⟩ := minimize f a
  have : Nontrivial X.V := ind.1
  obtain ⟨y,ny⟩ := exists_ne (0 : X.V)
  obtain ⟨x,hx⟩ := b.1 y
  obtain ⟨j,_,nj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, g i (x i) ≠ 0 from hx.trans_ne ny)
  let r := (g j).rangeRestrict.comp (LinearMap.proj j : (Fin n → P.V) →ₗ[A] P.V)
  have l : ker (total g) ≤ ker r := fun z hz ↦ mem_ker.mpr
    (Subtype.ext (mem_ker.mp (component_zero h s c no w b j hz)))
  let e := (total g).quotKerEquivOfSurjective b.1
  let t := ((ker (total g)).liftQ r l).comp e.symm.toLinearMap
  have ev (z) : t (total g z) = r z := by
    change (ker (total g)).liftQ r l (e.symm (e ((ker (total g)).mkQ z))) = _
    rw [e.symm_apply_apply]
    rfl
  have proj : ∀ z : range (g j), t z.val = z := by
    rintro ⟨_,v,rfl⟩
    have t' := ev (Pi.single j v)
    rw [total_one] at t'
    exact t'.trans (Subtype.ext (congrArg (g j) (show (Pi.single j v : Fin n → P.V) j = v by simp)))
  have comp := LinearMap.isCompl_of_proj proj
  rcases ind.2 _ _ comp with h0 | h0
  · exact (nj (DFunLike.congr_fun (range_eq_bot.mp h0) _)).elim
  · exact ⟨g j,range_eq_top.mp (by simpa only [h0,sup_bot_eq] using comp.sup_eq_top)⟩

theorem wall_finite [Infinite k] (no : Discrete k A) : ¬ InfiniteType (Wall C D) := by
  rintro ⟨X,w,i,n⟩
  apply no P.dim
  refine ⟨fun j ↦ (X j).V,fun _ ↦ inferInstance,fun _ ↦ inferInstance,fun _ ↦ inferInstance,
    fun _ ↦ inferInstance,fun _ ↦ inferInstance,fun j ↦ ?_,n⟩
  obtain ⟨q,e⟩ := cyclic_obj h s c no (w j) (i j)
  exact finrank_le_finrank_of_surjective (f := q.restrictScalars k) e

end Cover
end LiftingProblem.BT3.FinitePart
