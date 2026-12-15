module

public import LogRank.Interaction.Tensor.Step

/-! A single test and a drop in both fixed degrees on every sufficiently large section. -/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Module
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G ι κ α β : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (U : URep G ι) (V : URep G κ) (a : URep G α) (b : URep G β)
open Clifford Solvable
open Real (log exp)

def sectionLimit (m : ℝ) (d R : ℕ) : ℝ := detectorBudget m d R + log R

lemma sectionLimit_nn (m : ℝ) (d R : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 1 ≤ R) :
    0 ≤ sectionLimit m d R := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hh := crossBudget_nn hm hd' hr'
  have h := Real.log_nonneg hd'
  exact add_nonneg (mul_nonneg hh (by positivity)) (Real.log_nonneg hr')

variable [Fintype G] [Nonempty α] [Nonempty β] {a b} {m : ℝ} {d R : ℕ}

theorem large_step (hm : 1 ≤ m) (hR : 1 ≤ R)
    (hd : Fintype.card β ≤ d) (hia : a.Scalar) (hib : b.Scalar)
    (hoa : OrderBound a R) (hob : OrderBound b R)
    (h : LargeSection a b (sectionLimit m d R)) : Step a b m R := by
  obtain ⟨H,_,N,_,_,π,ρ,hπ,he,ha,hb,hf,hN⟩ := h
  obtain ⟨t,⟨P⟩⟩ := table_exists H
  have hd' : (1:ℝ) ≤ d := Nat.one_le_cast.mpr (Fintype.card_pos.trans_le hd)
  have hr' : (1:ℝ) ≤ R := Nat.one_le_cast.mpr hR
  have hX := orbit_of_scalar ρ P π a hπ ha hia he
  have hZ := orbit_of_scalar ρ P π b hπ hb hib he
  have hcard := (spectrum_card P π b hπ).trans hd
  obtain ⟨M,D,hi,hs,hcost,hmatch⟩ := matching_detector P π ρ hπ he hm hd' hr' hX hZ
    (Nat.cast_le.mpr hcard) (fun _ hx => Nat.cast_le.mpr (spectrum_order P π a hπ hoa hx))
    (fun _ hz => Nat.cast_le.mpr (spectrum_order P π b hπ hob hz))

  have hi' := hi.trans (Nat.mul_le_mul (spectrum_card P π a hπ) (spectrum_card P π b hπ))
  refine step_by_quotient P π ρ he hπ ha hb (zero_le_one.trans hm) hia hib hoa hob
    M hi' (res D) (permAction (dualAction (induced ρ D hs))) (res_move ρ D hs) ?_ ?_
  · intro x hx z hz h
    exact AddChar.ext _ _ fun n => (hmatch x hx z hz h n n.property).symm
  intro x hx h₁ h₂
  have hsize := (singleton_size D P π a b hπ hf ha hb h₁ h₂).trans
    (Nat.mul_le_mul_left _ (spectrum_order P π a hπ hoa hx))
  have hh := log_mono_nat Nat.card_pos hsize
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr AddSubgroup.index_pos.ne')
    (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hR))] at hh
  exact hN.not_ge (hh.trans (add_le_add hcost le_rfl))

end LogRank.Interaction.Tensor
