module
public import LogRank.PPTPacking.Walsh
public import LogRank.PPTPacking.Batch

/-!
# Parity depth and communication controlled by nonzero Fourier pair counts
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {G : Type} [AddCommGroup G] [Fintype G] {κ : ℝ}

lemma multiplicity_le (f : G → Bool) (g : AddChar G ℂ) : multiplicity f g ≤ sparsity f := by
  let S := univ.filter (fun p => pairSum f p = g)
  have h : Set.InjOn Prod.fst (↑S : Set (↥(support f) × ↥(support f))) := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
    change a = c at he
    subst c
    have he' := ((mem_filter.mp ha).2).trans (mem_filter.mp hc).2.symm
    change a.val + b.val = a.val + d.val at he'
    rw [show b = d from Subtype.ext (add_left_cancel he')]
  have he := card_le_univ (S.image Prod.fst)
  rw [card_image_of_injOn h,Fintype.card_coe] at he
  exact he

theorem translate_count (hG : ∀ x : G, x+x=0) (f : G → Bool)
    (hk : 1 ≤ κ) (hb : ∀ g, g ≠ 0 → (multiplicity f g:ℝ) ≤ κ) :
    log (univ.image (addTable f)).card ≤ rowCost (sparsity f) (1/(2*κ)) := by
  let t := min κ (sparsity f : ℝ)
  have hr : 1 ≤ sparsity f := sparsity_pos f
  have ht : 1 ≤ t := le_min hk (Nat.one_le_cast.mpr hr)
  have he (g) (hg : g ≠ 0) : (multiplicity f g:ℝ) ≤ t :=
    le_min (hb g hg) (Nat.cast_le.mpr (multiplicity_le f g))
  have h := (represents_add hG f).rows (column_frame hG f) ht (multiplicity_bound hG f ht he)
  rw [Fintype.card_coe] at h
  have hp : 0 < t := zero_lt_one.trans_le ht
  have h₂ := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hlog := log_nonneg (show 1 ≤ 2*t by linarith)
  have hlog' := log_nonneg (show (1:ℝ) ≤ 2*sparsity f by
    have hh : (1:ℝ) ≤ sparsity f := Nat.one_le_cast.mpr hr
    linarith only [hh])
  have hlow : 0 < κ := zero_lt_one.trans_le hk
  have h₁ : t ≤ κ := min_le_left _ _
  have h₂' : t ≤ sparsity f := min_le_right _ _
  refine h.trans (le_trans ?_ (rowCost_bound hr (1/(2*κ))))
  change log 2 + bound (sparsity f) t (1/(2*t)) ≤ _
  unfold bound
  gcongr

def xorCost (r : ℕ) (κ : ℝ) :=
  1 + 2^28 * κ^2 * log (2 + 2*(r:ℝ))^3 / (log 2)^2

lemma cost_eq (r : ℕ) (κ : ℝ) : rowCost r (1/(2*κ)) / log 2 = xorCost r κ := by
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  unfold rowCost xorCost
  rw [add_div,div_self ht.ne']
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,← inv_pow,inv_inv]
  ring

/-- The parity queries may all be chosen before seeing the input.
The information bound also gives a one-way message for the addition table. -/
theorem xor_bound (hG : ∀ x : G, x+x=0) (f : G → Bool)
    (hk : 1 ≤ κ) (hb : ∀ g, g ≠ 0 → (multiplicity f g:ℝ) ≤ κ) :
    let B := xorCost (sparsity f) κ
    (∃ k : ℕ, ParityTree f k ∧ (k:ℝ) ≤ B) ∧
    (∃ k : ℕ, Sim.Sends (addTable f) k ∧ Protocol (addTable f) (k+1) ∧
      ((k+1:ℕ):ℝ) ≤ 1 + 2*B) ∧ JointRectangle (addTable f) (1 + 2*B) := by
  have h := translate_count hG f hk hb
  obtain ⟨k,hk',hk''⟩ := translate_parity hG f
  have he : (k:ℝ) * log 2 ≤ rowCost (sparsity f) (1/(2*κ)) := by
    have hv := log_le_log (by positivity : (0:ℝ) < (2:ℝ)^k)
      (show (2:ℝ)^k ≤ (univ.image (addTable f)).card by exact_mod_cast hk'')
    rw [log_pow] at hv
    exact hv.trans h
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨⟨k,hk',((le_div_iff₀ ht).mpr he).trans_eq (cost_eq _ _)⟩,?_⟩
  have hp := protocol_of_rows h
  rw [show bitCost (sparsity f) (1/(2*κ)) = 1 + 2*xorCost (sparsity f) κ
    by
      unfold bitCost xorCost
      simp only [div_eq_mul_inv,_root_.mul_inv_rev,← inv_pow,inv_inv]
      ring] at hp
  exact hp

end LogRank.PPT.Packing
