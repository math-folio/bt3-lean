module
public import LiftingProblem.BT3Diagram

/-! # B1. A graph and four lines force a reverse map -/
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
variable {D : Type u} [Field D] [Algebra k D]
    {S : Fin 2 → Fin 2 → Submodule k (Square D 3)}

def fourLines (t : D) : Config D (Fin 2) 3 2 6 :=
  ![![![![0,0,1], ![0,0,0]], ![![1,0,0], ![0,0,0]]],
    ![![![0,0,0], ![0,0,1]], ![![0,0,0], ![1,0,0]]],
    ![![![1,0,0], ![0,0,0]], ![![0,0,0], ![0,0,0]]],
    ![![![0,0,0], ![0,1,0]], ![![0,0,0], ![0,0,0]]],
    ![![![0,0,0], ![0,0,0]], ![![0,1,0], ![0,1,0]]],
    ![![![0,0,0], ![0,0,0]], ![![0,0,1], ![0,0,t]]]]

theorem four_lines [Infinite D] (nf : Diagram S) (f : ∀ x ∈ S 1 0, x 0 2 = 0)
    (g : ∀ x ∈ S 0 1, x = 0) : False := by
  let v := Infinite.natEmbedding D
  obtain ⟨p,q,n,r,s,m,h,e⟩ := nf 2 6 (fun i ↦ fourLines (v i))
  choose u a using h
  have diag (i b y z) : r i i b y z z = (u i).val b y := by rw [a i b y z z le_rfl,ite_eq_left rfl]
  have no (a b) : r 0 1 a b = 0 := g _ (m _ _ _ _)
  have no' (a b) : r 1 0 a b 0 2 = 0 := f _ (m _ _ _ _)
  have h000 := e 0 0 2 0
  have h001 := e 0 0 2 1
  have h010 := e 0 1 2 0
  have h011 := e 0 1 2 1
  have h100 := e 1 0 0 0
  have h101 := e 1 0 0 1
  have h110 := e 1 1 0 0
  have h111 := e 1 1 0 1
  have z := e 0 1 0 2
  have w := e 0 0 1 3
  have x := e 1 0 1 4
  have y := e 1 1 1 4
  have b := e 1 0 2 5
  have c := e 1 1 2 5
  simp [Fin.sum_univ_two,Fin.sum_univ_three,Fin.sum_univ_six,fourLines,no,no',diag]
    at h000 h001 h010 h011 h100 h101 h110 h111 z w x y b c
  have eq (i j : Fin 2) : (u 1).val i j = (u 0).val i j := by
    fin_cases i <;> fin_cases j
    · exact h100.trans h000.symm
    · exact h101.trans h001.symm
    · exact h110.trans h010.symm
    · exact h111.trans h011.symm
  simp only [eq,z,w,zero_mul,add_zero,zero_add] at x y b c
  have nz : (u 0).val 0 0 ≠ 0 := by
    intro bad
    apply (u 0).ne_zero
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact bad
    · exact w
    · exact z
    · exact y.trans (x.symm.trans bad)
  rw [y,x.symm,← b] at c
  exact n (v.injective (mul_left_cancel₀ nz c))

end Direct
end Extension
end LiftingProblem.BT3.FinitePart
