module

public import LogRank.ScaleTransfer.Measurement

/-! Representing a filtered tensor in the span of the two supported families. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open CubePower

variable {X H G : Type} [Fintype X] [Fintype H] [Fintype G]
  {μ : Law X} {a : Signal μ H} {d : Signal μ G} {P B : Mat H} {Q C : Mat G}

lemma columns_supported (h : Prepared a B P) (j : H) :
    ∃ c : X → ℝ, (∀ x, μ x = 0 → c x = 0) ∧
      ∀ i, P i j = ∑ x, c x * a.v x i := by
  obtain ⟨c,hc,he⟩ := h.span (Pi.single j 1)
  refine ⟨c,hc,fun i => ?_⟩
  rw [mulVec_single,MulOpposite.op_one,one_smul] at he
  simpa only [col_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun he i

lemma pair_supported (h : Prepared a B P) (h' : Prepared d C Q) (z : H × G → ℝ) :
    ∃ c : (H × G) × X × X → ℝ, (∀ i, c i ≠ 0 → 0 < μ i.2.2) ∧
      (P ⊗ₖ Q) *ᵥ z = combine c (fun i => prodVec (a.v i.2.1) (d.v i.2.2)) := by
  choose u _ hu using columns_supported h
  choose w hw hw' using columns_supported h'
  refine ⟨fun i => z i.1 * u i.1.1 i.2.1 * w i.1.2 i.2.2,?_,?_⟩
  · intro i hi
    exact (μ.nn _).lt_of_ne (fun he => hi (by simp only [hw i.1.2 _ he.symm,mul_zero]))
  funext i
  simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,
    kroneckerMap_apply,prodVec,hu,hw']
  rw [Fintype.sum_prod_type (α₁ := H × G)]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,sum_mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring

lemma prepared_root {B : Mat H} (h : Prepared a (Bᵀ * B) P) :
    Small (B * P) := by
  intro u
  rw [← mulVec_mulVec,← quad_gram]
  exact h.cap _

lemma pair_norm {B : Mat H} {C : Mat G}
    (h : Prepared a (Bᵀ * B) P) (h' : Prepared d (Cᵀ * C) Q) (z : H × G → ℝ) :
    vnorm ((B ⊗ₖ C) *ᵥ (P ⊗ₖ Q) *ᵥ z) ≤ vnorm z := by
  rw [mulVec_mulVec,← mul_kronecker_mul]
  exact sqrt_le_sqrt (small_kron (prepared_root h) (prepared_root h') z)

variable {b : ℕ}

lemma filtered_real (L : Gauge (Fin b → H)) (hb : 0 < b)
    (hcard : (Fintype.card L.J:ℝ)*512 ≤ 4^b)
    {v : H → ℝ} (hv : vnorm v = 1)
    (hl : ∀ j, cnorm (opC (L.B j) (pw b (lift v))) ≤ 1) (k : ℕ) :
    vnorm (filteredR L k v)^2 ≤ 1 + 1/256 := by
  rw [← cnorm_lift,filteredR_lift]
  exact block_small L hb hcard (by rw [cnorm_lift,hv]) hl _

lemma prepared_blocks (a : Signal μ H) (L : Gauge (Fin b → H)) (hb : 0 < b)
    (hcard : (Fintype.card L.J:ℝ)*512 ≤ 4^b)
    (hl : ∀ x, 0 < μ x → ∀ j, cnorm (opC (L.B j) (pw b (lift (a.v x)))) ≤ 1)
    (k : ℕ) :
    ∃ P, Prepared (a.copies k) ((blockRoot L k)ᵀ * blockRoot L k) P := by
  apply prepare _ (gram_psd _) (block_dom _ _)
  apply μ.E_le_of_forall_le
  intro x hx
  rw [quad_gram,← vnorm_sq]
  exact filtered_real L hb hcard (by rw [vnorm,a.unit x hx,sqrt_one]) (hl _ hx) _

end LogRank.ScaleTransfer.Coord
