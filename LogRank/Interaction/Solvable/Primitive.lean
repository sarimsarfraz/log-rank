module
public import LogRank.Interaction.Solvable.Blocks

/-!
# Abelian normal subgroups of a primitive unitary action

Pick a common eigenspace by minimizing a nonzero invariant subspace.
Every translate of the entire common eigenspace is another such space.
A nonorthogonal pair has equal eigenvalues at every group element.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Solvable
open GroupEntropy Module
open scoped Classical InnerProductSpace ComplexConjugate

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (U : Action G E)

lemma inner_invariant (g : G) (x y : E) : ⟪U.ρ g x, U.ρ g y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [U.adj, ← apply_mul, inv_mul_cancel, apply_one]

lemma eigen_inner {g : G} {x y : E} {c d : ℂ}
    (hx : U.ρ g x = c • x) (hy : U.ρ g y = d • y) (h : ⟪x,y⟫_ℂ ≠ 0) :
    conj c * d = 1 := by
  have he := inner_invariant U g x y
  rw [hx, hy, inner_smul_left, inner_smul_right, ← mul_assoc] at he
  exact mul_right_cancel₀ h (he.trans (one_mul _).symm)

lemma eigen_equal {g : G} {x y : E} {c d : ℂ}
    (hx : U.ρ g x = c • x) (hy : U.ρ g y = d • y) (h : ⟪x,y⟫_ℂ ≠ 0) :
    c = d := by
  have hn : x ≠ 0 := fun e => by simp [e] at h
  have he := eigen_inner U hx hx (inner_self_ne_zero.mpr hn)
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one he) (he.trans (eigen_inner U hx hy h).symm)

variable (N : Subgroup G)

def common (c : N → ℂ) : Submodule ℂ E :=
  ⨅ n : N, (U.ρ n).eigenspace (c n)

lemma mem_common (c : N → ℂ) (v : E) :
    v ∈ common U N c ↔ ∀ n : N, U.ρ n v = c n • v := by
  simp only [common, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

lemma translate_common [N.Normal] (c : N → ℂ) (g : G) (n : N) {v : E}
    (hv : v ∈ common U N c) :
    U.ρ n (U.ρ g v) = c (MulAut.conjNormal g⁻¹ n) • U.ρ g v := by
  have he : (n : G) * g = g * (MulAut.conjNormal g⁻¹ n : G) := by
    rw [MulAut.conjNormal_apply, inv_inv, ← mul_assoc, mul_inv_cancel_left]
  rw [← apply_mul, he, apply_mul, (mem_common U N c v).mp hv, map_smul]

lemma common_block [N.Normal] (c : N → ℂ) : Block U (common U N c) := by
  intro g x hx y hy hxy v hv
  rw [mem_common]
  intro n
  have he := eigen_equal U ((mem_common U N c x).mp hx n)
    (translate_common U N c g n hy) hxy
  exact (translate_common U N c g n hv).trans (by rw [he])

variable [FiniteDimensional ℂ E] [Nontrivial E]

lemma common_nonzero [IsMulCommutative N] : ∃ c : N → ℂ, common U N c ≠ ⊥ := by
  let P (k : ℕ) := ∃ W : Submodule ℂ E, W ≠ ⊥ ∧
    (∀ n : N, ∀ v ∈ W, U.ρ n v ∈ W) ∧ finrank ℂ W = k
  have h : ∃ k, P k := ⟨_,⊤,top_ne_bot,fun _ _ _ => Submodule.mem_top,rfl⟩
  obtain ⟨W,hw,hs,hr⟩ := Nat.find_spec h
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  have hev (n : N) : ∃ z : ℂ, ∀ v ∈ W, U.ρ n v = z • v := by
    let T := (U.ρ n).restrict (hs n)
    obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
    let L := W ⊓ (U.ρ n).eigenspace z
    have hl : L ≠ ⊥ := by
      have hv' : v.val ∈ L :=
        ⟨v.2, Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul)⟩
      intro e
      rw [e, Submodule.mem_bot] at hv'
      exact hv.2 (Subtype.ext hv')
    have hs' : ∀ k : N, ∀ x ∈ L, U.ρ k x ∈ L := by
      intro k x hx
      refine ⟨hs k x hx.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
      have hc : (n:G) * k = k * n := Subgroup.mem_centralizer_iff.mp
        ((Subgroup.le_centralizer_iff_isMulCommutative.mpr (inferInstance : IsMulCommutative N)) k.2) n n.2
      rw [← apply_mul, hc, apply_mul, Module.End.mem_eigenspace_iff.mp hx.2, map_smul]
    have hh : W ≤ L := by
      by_contra hn
      have hh : L < W := lt_of_le_not_ge inf_le_left hn
      exact Nat.find_min h ((Submodule.finrank_lt_finrank_of_lt hh).trans_eq hr) ⟨L,hl,hs',rfl⟩
    exact ⟨z,fun x hx => Module.End.mem_eigenspace_iff.mp (hh hx).2⟩
  choose c hc using hev
  refine ⟨c, fun he => hw (eq_bot_iff.mpr ?_)⟩
  rw [← he]
  exact fun x hx => (mem_common U N c x).mpr (fun n => hc n x hx)

variable {U}

theorem Primitive.scalar (h : Primitive U) [N.Normal] [IsMulCommutative N] :
    ∃ c : N → ℂ, ∀ n : N, ∀ v : E, U.ρ n v = c n • v := by
  obtain ⟨c,hc⟩ := common_nonzero U N
  have he := h _ hc (common_block U N c)
  exact ⟨c, fun n v => (mem_common U N c v).mp (by rw [he]; exact Submodule.mem_top) n⟩

end LogRank.Interaction.Solvable
