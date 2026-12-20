module
public import LiftingProblem.BT3GridPath

/-! # B2. Comparability between any two stages of three-step types -/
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

variable {P : Fin 2 → Fin 2 → Submodule k (Square D 3)}

theorem four_any [Infinite D] (nf : Diagram P) (i j : Fin 3)
    (f : ∀ x ∈ P 1 0, x j i = 0) (g : ∀ x ∈ P 0 1, x i j = 0) : False := by
  let v := Infinite.natEmbedding D
  let σ : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 2 i, Equiv.swap 0 j]
  obtain ⟨p,q,n,t,s,m,h,b⟩ := nf 2 6 (fun l y a z u ↦ fourLines (v l) y a z ((σ a).symm u))
  choose u a using h
  let r : Blocks D (Fin 2) 3 2 := fun l o c d ↦ (t l o c d).submatrix (σ l) (σ o)
  have diag (i b y z) : r i i b y z z = (u i).val b y := by
    change t i i b y (σ i z) (σ i z) = _
    rw [a i b y _ _ le_rfl,ite_eq_left rfl]
  have no (a b) : r 0 1 a b 2 0 = 0 := by
    change t 0 1 a b (Equiv.swap 2 i 2) (Equiv.swap 0 j 0) = _
    rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
    exact g _ (m _ _ _ _)
  have no' (a b) : r 1 0 a b 0 2 = 0 := by
    change t 1 0 a b (Equiv.swap 0 j 0) (Equiv.swap 2 i 2) = _
    rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
    exact f _ (m _ _ _ _)
  have e (i a z y) :
      (∑ j, ∑ b, ∑ o, r i j a b z o * fourLines (v p) y j b o) =
        ∑ o, s y o * fourLines (v q) o i a z := by
    have eq := b i a (σ i z) y
    rw [Equiv.symm_apply_apply] at eq
    refine Eq.trans ?_ eq
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    conv_rhs => rw [← Equiv.sum_comp (σ j)]
    simp only [Equiv.symm_apply_apply,r,Matrix.submatrix_apply]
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


namespace Chart
variable [IsSepClosed k] {ra : ResidueAction C W B U} {m : Indecomposable A U.V}
    {a : X ∈ C} {b : Y ∈ C} (s : Chart ra m a F 3) (t : Chart ra m b G 3)

theorem comparable [Module.Finite k A] [Infinite k] (tor : Torsion C) (nf : FiberNF C W B U)
    (f : AtomicOn B F) (g : AtomicOn B G) (ne : ¬ IsoOn B F G) (i j : Fin 3) :
    let _ := (test_field m).toField
    Grid.Live (s.space t) j i ∨ Grid.Live (t.space s) i j := by
  let _ := (test_field m).toField
  have : Infinite (Residue U) := Infinite.of_injective (algebraMap k (Residue U))
    (algebraMap k (Residue U)).injective
  intro _
  by_contra! a
  exact four_any (s.pair_diagram t tor nf f g ne) i j
    (fun x h ↦ by by_contra y; exact a.1 ⟨x,h,y⟩)
    (fun x h ↦ by by_contra y; exact a.2 ⟨x,h,y⟩)

end Chart
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
