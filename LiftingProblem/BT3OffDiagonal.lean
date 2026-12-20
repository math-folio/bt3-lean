module
public import LiftingProblem.BT3TopRow

/-! # B1. Extracting the opposite corner and forcing triangularity -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}
open LiftingProblem.BT3.FinitePart.Subspace
namespace Direct
open LiftingProblem.BT3.FinitePart.Subspace.Triangle
variable {D : Type u} [Field D] [Algebra k D]
    {L R : Subalgebra k (Square D 3)} {S T : Submodule k (Square D 3)}

theorem down_cube : down D * down D * down D = 0 := by
  unfold down
  rw [Triangle.mul,Triangle.mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat]

theorem last_nonzero {M : Type u} [Zero M] (f : M → M) (p : M → Prop) (a : ∀ x, p x → p (f x))
    (h : ∀ x, f (f (f x)) = 0) {x : M} (m : p x) (e : x ≠ 0) :
    ∃ y, p y ∧ y ≠ 0 ∧ f y = 0 := by
  by_cases n : f x = 0
  · exact ⟨x,m,e,n⟩
  by_cases z : f (f x) = 0
  · exact ⟨_,a x m,n,z⟩
  exact ⟨_,a _ (a x m),z,h x⟩

theorem Bimodule.extract (h : Bimodule L R S) {x : Square D 3} (m : x ∈ S) (n : x ≠ 0) :
    ∃ a : D, a ≠ 0 ∧ mat 0 0 0 a ∈ S := by
  obtain ⟨y,v,w,b⟩ := last_nonzero (down D * ·) (· ∈ S)
    (fun _ e ↦ h.left _ h.target.shift _ e)
    (fun z ↦ by rw [← mul_assoc,← mul_assoc,down_cube,zero_mul]) m n
  obtain ⟨z,⟨r,u⟩,e,l⟩ := last_nonzero (· * down D) (fun a ↦ a ∈ S ∧ down D * a = 0)
    (fun _ p ↦ ⟨h.right _ p.1 _ h.source.shift,by rw [← mul_assoc,p.2,zero_mul]⟩)
    (fun z ↦ by rw [mul_assoc,mul_assoc,← mul_assoc (down D),down_cube,mul_zero]) ⟨v,b⟩ w
  have a (j : Fin 3) : z 0 j = 0 := (down_left z j).2.1.symm.trans (by rw [u]; rfl)
  have c (j : Fin 3) : z 1 j = 0 := (down_left z j).2.2.symm.trans (by rw [u]; rfl)
  have d (i : Fin 3) : z i 1 = 0 := (down_right z i).1.symm.trans (by rw [l]; rfl)
  have f (i : Fin 3) : z i 2 = 0 := (down_right z i).2.1.symm.trans (by rw [l]; rfl)
  have eq : z = mat 0 0 0 (z 2 0) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact a _ | exact c _ | exact d _ | exact f _
  refine ⟨z 2 0,fun bad ↦ e (eq.trans ?_),eq ▸ r⟩
  rw [bad]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def Coupled (L : Subalgebra k (Square D 3)) :=
  ∀ x ∈ L, x 0 0 = 0 → x 1 0 = x 2 1

theorem coupled_or_full (h : HasShift L) :
    Coupled L ∨ ∀ a x y z, mat a x y z ∈ L := by
  rcases Triangle.classify h (Field.toIsField D) with t | ⟨δ,_,e⟩
  · exact Or.inr t
  left
  intro x m n
  obtain ⟨a,u,v,z,rfl⟩ := h.only _ m
  change a = 0 at n
  subst a
  exact sub_eq_zero.mp (((e _ _ _ _).mp m).trans (map_zero _))

theorem forced_lower (c : Coupled L) (d : Coupled R)
    (p : ∀ x ∈ S, ∀ y ∈ T, y*x ∈ L ∧ x*y ∈ R)
    {a : D} (n : a ≠ 0) (b : mat 0 0 0 a ∈ T) {x : Square D 3} (m : x ∈ S)
    (z : x 0 2 = 0) : Lower x := by
  obtain ⟨u,v⟩ := p _ m _ b
  have g := c _ u (by simp [Matrix.mul_apply,Fin.sum_univ_three,mat])
  have h := d _ v (by simp [Matrix.mul_apply,Fin.sum_univ_three,mat,z])
  simp [Matrix.mul_apply,Fin.sum_univ_three,mat,n] at g h
  intro i j l
  fin_cases i <;> fin_cases j <;> first | exact z | exact g | exact h | exact (by cases (by decide : ¬ _ ) l)

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
