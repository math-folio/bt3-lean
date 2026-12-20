module
public import LiftingProblem.BT3Columns
/-! # A stationary representation is a summand of a constant family -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Filter Module Matrix MvPolynomial
universe u
variable {k K E A J n m σ : Type u} [Field k] [Field K] [Field E] [Algebra k K]
  [Algebra k E] [Ring A] [Algebra k A] [Fintype J] [Fintype n] [DecidableEq n]

variable [Fintype m]

omit [Fintype J] in
theorem retract_project (x : K →+* E) (D : J → Matrix n n K) (C : J → Matrix m m K)
    (B : Matrix m n K) (Q : Matrix n m E)
    (e : Q * B.map x = 1)
    (p : ∀ i, B * D i = C i * B)
    (q : ∀ i, Q * (C i).map x = (D i).map x * Q) : retract D C :=
  letI := x.toAlgebra
  let ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := E))
  ⟨B,Q.map f,(Block.coeff_right Q B f).symm.trans
    ((congrArg (fun M ↦ Matrix.map M f) e).trans (Matrix.map_one f (map_zero f) hf)),p,
    fun i ↦ (Block.coeff_right Q (C i) f).symm.trans
      ((congrArg (fun M ↦ Matrix.map M f) (q i)).trans (Block.coeff_left (D i) Q f))⟩

omit [Fintype J] in
theorem retract_factor (D : J → Matrix n n (RationalField k σ))
    (C : J → Matrix m m k) (P : Matrix n m (RationalField k σ))
    (hp : LinearIndependent k (fun i r ↦ P r i))
    (hc : ∀ i, D i * P = P * (C i).map (algebraMap k _))
    (B : Matrix m n (RationalField k σ)) (H : Matrix n n (Double k σ))
    (hu : IsUnit H) (he : P.map (base k σ) * B.map (other k σ) = H)
    (hh : ∀ i, H * (D i).map (other k σ) = (D i).map (base k σ) * H) :
    retract D (fun i ↦ (C i).map (algebraMap k _)) := by
  let N := fun i ↦ (C i).map (algebraMap k (RationalField k σ))
  let L := P.map (base k σ)
  have eq (i : J) : (D i).map (base k σ) * L = L * (N i).map (other k σ) := by
    dsimp only [L,N]
    rw [← Matrix.map_mul,hc,Matrix.map_mul]
    simp only [Matrix.map_map,Function.comp_def,AlgHom.commutes,other_const]
  obtain ⟨u,eu⟩ := hu
  rw [← eu] at he hh
  let G := (↑u⁻¹ : Matrix n n (Double k σ))
  have inv : G * u.val = 1 := u.inv_val
  have hg (i : J) : G * (D i).map (base k σ) = (D i).map (other k σ) * G := by
    conv => lhs; rhs; rw [← Matrix.mul_one ((D i).map _),← u.val_inv,← Matrix.mul_assoc,← hh]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,inv,Matrix.one_mul]
    rfl
  apply retract_project (other k σ) D N B (G * L)
  · rw [Matrix.mul_assoc,show L * B.map (other k σ) = u.val from he,inv]
  · intro i
    apply cancel_columns P hp
    rw [Matrix.map_mul,Matrix.map_mul,← Matrix.mul_assoc,he,hh,← Matrix.mul_assoc,
      ← eq,Matrix.mul_assoc,show L * B.map (other k σ) = u.val from he]
  · intro i
    rw [Matrix.mul_assoc,← eq,← Matrix.mul_assoc,hg,Matrix.mul_assoc]


omit [Fintype J] in
theorem Escapes.infinite {D : J → Matrix n n K} (h : Escapes k D) : Infinite K :=
  ⟨fun hf ↦ by
    classical
    let : Finite K := hf
    let : Finite k := Finite.of_injective _ (algebraMap k K).injective
    let b := Module.Free.chooseBasis k K
    exact h _ _ (split_regular b D)⟩

theorem not_escapes (b : Basis J k A) (D : A →ₐ[k] Matrix n n (RationalField k σ))
    (st : Stationary k A n) : ¬ Escapes k (fun i ↦ D (b i)) := by
  classical
  intro e
  let T := RationalField k σ
  let S := Double k σ
  have : Infinite T := e.infinite
  have : Infinite (Double k σ) := Infinite.of_injective _ (base k σ).injective
  obtain ⟨G,hu,hg⟩ := two_copies b D st
  obtain ⟨d,p,hp⟩ := clear (R := MvPolynomial σ T) (fun a : n × n ↦ G a.1 a.2)
  obtain ⟨ι,fi,v,z,hz⟩ := polynomial_columns p
  obtain ⟨W,fw,hw,ha⟩ := stable b D v
  let c := Module.Free.chooseBasis k W
  obtain ⟨B,hB⟩ := factor_columns c (fun i ↦ ⟨_,hw i⟩) z
  choose C hc using fun i ↦ stable_columns c (D (b i)) (ha _)
  have li : LinearIndependent k (fun i r ↦ columns c r i) :=
    c.linearIndependent.map' W.subtype W.ker_subtype
  exact e _ C (retract_factor _ C (columns c) li hc B (d • G) (hu.smul d)
    (Matrix.ext fun r j ↦ (hB r j).trans ((hz r j).symm.trans (hp (r,j))))
    (fun i ↦ by rw [Matrix.smul_mul,Matrix.mul_smul,hg]))

end LiftingProblem.BT3.Parameter
