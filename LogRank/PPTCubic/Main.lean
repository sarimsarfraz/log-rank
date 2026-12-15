module
public import LogRank.PPTCubic.Sharp

/-!
# Communication from fourth moments and parity depth from pair counts
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {G : Type} [AddCommGroup G] [Fintype G] {κ : ℝ}

/-- A uniform variance bound controls the number of distinct translates. -/
theorem translate_count (hG : ∀ x : G, x+x=0) (f : G → Bool) (hk : 1 ≤ κ)
    (hb : ∀ s, s ≠ 0 → (multiplicity f s : ℝ) ≤ κ) :
    log (univ.image (addTable f)).card ≤ rowCost (sparsity f) κ := by
  have he := frame_rows (represents_add hG f) (column_frame hG f) hk
    (multiplicity_bound hG f hk hb)
  rw [Fintype.card_coe] at he
  exact he

/-- Here B is linear in the collision multiplicity and quadratic in log(1+r).
The parity characters may be chosen all at once. -/
theorem xor_bound (hG : ∀ x : G, x+x=0) (f : G → Bool) (hk : 1 ≤ κ)
    (hb : ∀ s, s ≠ 0 → (multiplicity f s : ℝ) ≤ κ) :
    let B := depth (sparsity f) κ
    (∃ S ⊆ support f, (S.card:ℝ) ≤ B ∧
      ∀ x y, (∀ q ∈ S, q x = q y) → f x = f y) ∧
    (∃ k : ℕ, ParityTree f k ∧ (k:ℝ) ≤ B) ∧
    (∃ k : ℕ, Sim.Sends (addTable f) k ∧ Protocol (addTable f) (k+1) ∧
        ((k+1:ℕ):ℝ) ≤ 1+2*B) ∧ JointRectangle (addTable f) (1+2*B) := by
  have h := translate_count hG f hk hb
  obtain ⟨S,hS,hc,hf⟩ := translated_patterns f
  have he : (S.card:ℝ) * log 2 ≤ rowCost (sparsity f) κ := by
    have hv := log_le_log (by positivity : (0:ℝ) < (2:ℝ)^S.card)
      (show (2:ℝ)^S.card ≤ (univ.image (addTable f)).card by exact_mod_cast hc)
    rw [log_pow] at hv
    exact hv.trans h
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have hs := ((le_div_iff₀ ht).mpr he).trans_eq (depth_eq _ _)
  have hq := Queries.of_fibers (Q:=fun q => q ∈ support f) (f:=f) (n:=0)
    S (fun _ hi => hS hi) (fun x => ⟨_,.leaf (f x) 0,fun y hy =>
      hf x y (fun q hq => (hy q hq).symm)⟩)
  rw [zero_add] at hq
  exact ⟨⟨S,hS,hs,hf⟩,⟨S.card,hq.toParityTree hG,hs⟩,from_rows hk h⟩

end LogRank.PPT.Cubic

#print axioms LogRank.PPT.Cubic.packing
#print axioms LogRank.PPT.Cubic.frame_rows
#print axioms LogRank.PPT.Cubic.communication
#print axioms LogRank.PPT.Cubic.walsh_variance
#print axioms LogRank.PPT.Cubic.xor_bound
