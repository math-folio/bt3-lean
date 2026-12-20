module
public import LiftingProblem.BT3WallGenerator

/-! # A3. Choosing a presentation of minimum total rank -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
namespace Presentation
variable {P X : Obj k A} {n : ℕ}

def total (f : Fin n → (P.V →ₗ[A] X.V)) : (Fin n → P.V) →ₗ[A] X.V where
  toFun x := ∑ i, f i (x i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum]

theorem total_apply (f : Fin n → (P.V →ₗ[A] X.V)) (x : Fin n → P.V) :
    total f x = ∑ i, f i (x i) := rfl

theorem total_one (f : Fin n → (P.V →ₗ[A] X.V)) (i : Fin n) (x : P.V) :
    total f (Pi.single i x) = f i x := by
  rw [total_apply,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · exact fun j _ e ↦ by rw [Pi.single_eq_of_ne e,map_zero]
  · simp

def cost (f : Fin n → (P.V →ₗ[A] X.V)) : ℕ := ∑ i, (X.sub (range (f i))).dim

def Best (f : Fin n → (P.V →ₗ[A] X.V)) :=
  Surjective (total f) ∧ ∀ g : Fin n → (P.V →ₗ[A] X.V), Surjective (total g) → cost f ≤ cost g

theorem minimize (f : Fin n → (P.V →ₗ[A] X.V)) (e : Surjective (total f)) :
    ∃ g : Fin n → (P.V →ₗ[A] X.V), Best g := by
  classical
  let p := fun d ↦ ∃ g : Fin n → (P.V →ₗ[A] X.V), Surjective (total g) ∧ cost g = d
  have ex : ∃ d, p d := ⟨_,f,e,rfl⟩
  obtain ⟨g,s,r⟩ := Nat.find_spec ex
  exact ⟨g,s,fun l t ↦ r.le.trans (Nat.find_min' ex ⟨l,t,rfl⟩)⟩

theorem exchange (f : Fin n → (P.V →ₗ[A] X.V)) (e : Best f) (i : Fin n)
    (a : Fin n → Module.End A P.V) (t : P.V →ₗ[A] X.V)
    (eq : ∀ x, t x = f i x + ∑ j ∈ Finset.univ.erase i, f j (a j x)) :
    ¬ ker (f i) < ker t := by
  intro lt
  let g := fun j ↦ if j = i then t else f j
  have sur : Surjective (total g) := by
    intro y
    obtain ⟨x,rfl⟩ := e.1 y
    let z := fun j ↦ if j = i then x i else x j - a j (x i)
    refine ⟨z,?_⟩
    rw [total_apply,total_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ f j (x j)) (Finset.mem_univ i)]
    have m : ∀ j ∈ Finset.univ.erase i, g j (z j) = f j (x j) - f j (a j (x i)) := by
      intro j hj
      simp only [z,g,ite_eq_right (Finset.mem_erase.mp hj).1,map_sub]
    rw [Finset.sum_congr rfl m,Finset.sum_sub_distrib,
      show g i (z i) = t (x i) by simp [g,z],eq]
    abel
  have b := e.2 g sur
  apply b.not_gt
  have l : (X.sub (range t)).dim < (X.sub (range (f i))).dim := by
    have l' : (ker (f i)).restrictScalars k < (ker t).restrictScalars k :=
      lt_of_le_not_ge lt.le (fun bad ↦ lt.not_ge bad)
    have r := Submodule.finrank_lt_finrank_of_lt l'
    have m := ((f i).restrictScalars k).finrank_range_add_finrank_ker
    have o := (t.restrictScalars k).finrank_range_add_finrank_ker
    rw [range_restrictScalars,ker_restrictScalars] at m o
    change finrank k ((range t).restrictScalars k) < finrank k ((range (f i)).restrictScalars k)
    omega
  unfold cost
  apply Finset.sum_lt_sum
  · intro j _
    by_cases z : j = i
    · subst j; simpa only [g,ite_eq_left rfl] using l.le
    · simp [g,z]
  · exact ⟨i,Finset.mem_univ _,by simpa only [g,ite_eq_left rfl] using l⟩

end Presentation
variable {C D : Set (Obj k A)} {X Y S : Obj k A}
variable {P : Obj k A} {p : P.V →ₗ[A] S.V}
namespace Cover
variable (h : First C D) (s : LeastDiff D C S) (c : Cover (Wall C D) P S p)

open Presentation
include h s c

theorem present {X : Obj k A} (w : X ∈ Wall C D) :
    ∃ n, ∃ f : Fin n → (P.V →ₗ[A] X.V), Surjective (total f) := by
  rcases subsingleton_or_nontrivial X.V with z | z
  · exact ⟨0,0,fun y ↦ ⟨0,Subsingleton.elim _ _⟩⟩
  obtain ⟨q,e,m,l⟩ := h.wall_epi s w z
  obtain ⟨t,ht⟩ := c.proj w c.tgt q e p
  obtain ⟨n,f,hf⟩ := present m
  let g : Fin (n+1) → (P.V →ₗ[A] X.V) := Fin.cons t (fun i ↦ (ker q).subtype.comp (f i))
  refine ⟨n+1,g,fun y ↦ ?_⟩
  obtain ⟨x,hx⟩ := c.onto (q y)
  have hy : y - t x ∈ ker q := mem_ker.mpr (by
    rw [map_sub,show q (t x) = q y from (DFunLike.congr_fun ht x).trans hx,sub_self])
  obtain ⟨a,ha⟩ := hf ⟨_,hy⟩
  refine ⟨Fin.cons x a,?_⟩
  have z : ∑ i, (ker q).subtype (f i (a i)) = y - t x :=
    (map_sum _ _ _).symm.trans (congrArg (ker q).subtype ha)
  rw [total_apply,Fin.sum_univ_succ]
  simp only [g,Fin.cons_zero,Fin.cons_succ]
  exact (congrArg (t x + ·) z).trans (add_sub_cancel _ _)
termination_by X.dim

end Cover
end LiftingProblem.BT3.FinitePart
