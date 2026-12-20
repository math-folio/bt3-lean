module

public import LiftingProblem.BT3FilterRadical

/-! # I1. Bases adapted to the powers of the Jacobson radical -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Polynomial Matrix Module
universe u

variable {k m V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- Extend a linearly independent set along a finite descending filtration. -/
theorem filtration_set (U : ℕ → Submodule k V) (anti : Antitone U)
    {d : ℕ} (hd : U d = ⊥) :
    ∃ s : Set V, LinearIndepOn k id s ∧
      ∀ n, U n ≤ Submodule.span k (s ∩ ↑(U n)) :=
  let P := fun i ↦ ∃ s : Set V, LinearIndepOn k id s ∧ s ⊆ U i ∧
    ∀ n, i ≤ n → U n ≤ Submodule.span k (s ∩ ↑(U n))
  have base : P d :=
    ⟨∅,linearIndepOn_empty _ _,Set.empty_subset _,fun _ h ↦
      (anti h).trans (hd.le.trans bot_le)⟩
  have step (i : ℕ) (_ : i < d) (h : P (i+1)) : P i :=
    let ⟨s,ind,sub,sp⟩ := h
    have le : s ⊆ U i := fun _ hv ↦ anti (Nat.le_succ i) (sub hv)
    ⟨_,ind.linearIndepOn_extend le,ind.extend_subset le,fun n hn ↦
      (Nat.eq_or_lt_of_le hn).elim (fun e ↦ e ▸
        show U i ≤ Submodule.span k (ind.extend le ∩ ↑(U i)) by
          rw [Set.inter_eq_self_of_subset_left (ind.extend_subset le),
            ind.span_extend_eq_span le,Submodule.span_eq])
        (fun lt ↦ (sp n lt).trans (Submodule.span_mono
          (Set.inter_subset_inter_left _ (ind.subset_extend le))))⟩
  let ⟨s,ind,_,sp⟩ := Nat.decreasingInduction (motive := fun i _ ↦ P i)
    step base (Nat.zero_le d)
  ⟨s,ind,fun n ↦ sp n (Nat.zero_le n)⟩


theorem filtration_basis (b₀ : Basis m k V) (U : ℕ → Submodule k V)
    (anti : Antitone U) (h0 : U 0 = ⊤) {d : ℕ} (hd : U d = ⊥) :
    ∃ (b : Basis m k V) (lev : m → ℕ), (∀ i, lev i ≠ 0) ∧
      ∀ f : V →ₗ[k] V, (∀ n v, v ∈ U n → f v ∈ U (n+1)) →
        ∀ i j, lev i ≤ lev j → b.repr (f (b j)) i = 0 := by
  classical
  exact
    let ⟨s,ind,sp⟩ := filtration_set U anti hd
    have ls : LinearIndependent k (fun x : s ↦ x.val) := ind
    have full : ⊤ ≤ Submodule.span k (Set.range fun x : s ↦ x.val) :=
      (h0.ge.trans (sp 0)).trans (Submodule.span_mono fun x hx ↦ ⟨⟨x,hx.1⟩,rfl⟩)
    let b := Basis.mk ls full
    let e := b.indexEquiv b₀
    have ex (i : s) : ∃ n, b i ∉ U n :=
      ⟨d,fun h ↦ b.ne_zero i ((Submodule.mem_bot k).mp (hd ▸ h))⟩
    let l := fun i ↦ Nat.find (ex i)
    have nl (i : s) : b i ∉ U (l i) := Nat.find_spec (ex i)
    have pos (i : s) : l i ≠ 0 := fun h ↦ nl i (by rw [h,h0]; exact Submodule.mem_top)
    have vanish (i : s) : U (l i) ≤ LinearMap.ker (b.coord i) :=
      (sp _).trans (Submodule.span_le.mpr fun x hx ↦
        let j : s := ⟨x,hx.1⟩
        have hj : b j = x := Basis.mk_apply ls full j
        have ne : j ≠ i := fun h ↦ nl i ((h ▸ hj : b i = x).symm ▸ (show x ∈ U (l i) from hx.2))
        LinearMap.mem_ker.mpr (by rw [← hj,Basis.coord_apply,Basis.repr_self_apply,ite_eq_right ne]))
    have tri (f : V →ₗ[k] V) (hf : ∀ n v, v ∈ U n → f v ∈ U (n+1))
        (i j : s) (h : l i ≤ l j) : b.repr (f (b j)) i = 0 :=
      have hy : b j ∈ U (l j - 1) :=
        not_not.mp (Nat.find_min (ex j) (Nat.sub_lt (Nat.pos_of_ne_zero (pos j)) Nat.one_pos))
      have hz := hf _ _ hy
      LinearMap.mem_ker.mp (vanish i (anti (h.trans
        (Nat.sub_add_cancel (Nat.pos_of_ne_zero (pos j))).ge) hz))
    ⟨b.reindex e, l ∘ e.symm, fun i ↦ pos _,
      fun f hf i j h ↦ by rw [Basis.reindex_apply,Basis.repr_reindex,
        Finsupp.equivMapDomain_apply]; exact tri f hf _ _ h⟩

variable [Fintype m] [DecidableEq m]

/-- The span of the images of the d-th radical power. -/
def radLevel (Z : Subalgebra k (Matrix m m k)) (d : ℕ) : Submodule k (m → k) :=
  Submodule.span k {w | ∃ (y : Z) (_ : y ∈ Ring.jacobson Z ^ d) (v : m → k),
    y.val *ᵥ v = w}

theorem radLevel_zero (Z : Subalgebra k (Matrix m m k)) : radLevel Z 0 = ⊤ :=
  top_unique fun v _ ↦ Submodule.subset_span
    ⟨1,by rw [Submodule.pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top, v,one_mulVec _⟩

theorem radLevel_anti (Z : Subalgebra k (Matrix m m k)) : Antitone (radLevel Z) :=
  fun _ _ h ↦ Submodule.span_mono fun _ ⟨y,hy,v,e⟩ ↦
    ⟨y,Ideal.pow_le_pow_right h hy,v,e⟩

theorem radLevel_ends (Z : Subalgebra k (Matrix m m k)) : ∃ d, radLevel Z d = ⊥ :=
  letI : IsArtinianRing Z := IsArtinianRing.of_finite k Z
  let ⟨d,hd⟩ := IsArtinianRing.isNilpotent_jacobson Z
  ⟨d,bot_unique (Submodule.span_le.mpr fun _ ⟨y,hy,v,e⟩ ↦
    have ey : y = 0 := Ideal.mem_bot.mp (hd.trans Ideal.zero_eq_bot ▸ hy)
    (Submodule.mem_bot k).mpr (e.symm.trans (by rw [ey,Subalgebra.coe_zero,zero_mulVec])))⟩

theorem radLevel_next {Z : Subalgebra k (Matrix m m k)} (y : Z)
    (hy : y ∈ Ring.jacobson Z) (n : ℕ) :
    radLevel Z n ≤ (radLevel Z (n+1)).comap y.val.mulVecLin :=
  Submodule.span_le.mpr fun _ ⟨z,hz,v,e⟩ ↦
    Submodule.subset_span ⟨y*z,by rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hy hz,v,
      by rw [← e,mulVecLin_apply,mulVec_mulVec,Subalgebra.coe_mul]⟩

theorem inverse_matrices {n : Type u} [Fintype n] [DecidableEq n]
    (e : (m → k) ≃ₗ[k] (n → k)) :
    LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1 :=
  mulVec_injective (_root_.funext fun v ↦ by
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
      LinearEquiv.coe_coe,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,one_mulVec])

theorem radical_basis (Z : Subalgebra k (Matrix m m k)) :
    ∃ (L R : Matrix m m k) (lev : m → ℕ), L * R = 1 ∧ R * L = 1 ∧
      (∀ i, lev i ≠ 0) ∧ ∀ y : Z, y ∈ Ring.jacobson Z → ∀ i j,
        lev i ≤ lev j → (L * y.val * R) i j = 0 :=
  let ⟨_,hd⟩ := radLevel_ends Z
  let ⟨b,lev,pos,tri⟩ := filtration_basis (Pi.basisFun k m) _ (radLevel_anti Z)
    (radLevel_zero Z) hd
  let e := b.equivFun
  have hs (j : m) : e.symm (Pi.single j 1) = b j :=
    e.symm_apply_eq.mpr (_root_.funext fun i ↦ by
      simp only [e,Pi.single_apply,Basis.equivFun_self,eq_comm (a := i) (b := j)])
  ⟨_,_,lev,inverse_matrices e,inverse_matrices e.symm,pos,
    fun y hy i j h ↦ by
      rw [← col_apply (_ * y.val * _) j i,← mulVec_single_one,← mulVec_mulVec,← mulVec_mulVec,
        LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe,
        LinearEquiv.coe_coe,hs,Basis.equivFun_apply]
      exact tri y.val.mulVecLin (fun n _ hv ↦ radLevel_next y hy n hv) i j h⟩

end LiftingProblem.BT3.Block
