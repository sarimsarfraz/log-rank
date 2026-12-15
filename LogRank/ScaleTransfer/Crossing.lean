module

public import LogRank.ScaleTransfer.Empirical
public import LogRank.ScaleTransfer.PeakData

/-!
# First crossing on a union of balls

The conclusion gives a dual witness whose square is close in Hilbert
norm to a linear combination of the original squares. No convexity of
the set of observations is needed.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H I : Type} [Fintype H] [Fintype I]
  {v : I → H → ℂ} {c : I → ℂ} {y z : H → ℂ} {M ε : ℝ}
  {k j n t L : ℕ} {D : Set (H → ℂ)}

def level (v : I → H → ℂ) (c : I → ℂ) (k j : ℕ) (y : H → ℂ) :=
  cnorm (partialPower v c (k-j) j y)

lemma level_nn (v : I → H → ℂ) (c : I → ℂ) (k j : ℕ) (y : H → ℂ) :
    0 ≤ level v c k j y := cnorm_nn _

lemma level_zero (v : I → H → ℂ) (c : I → ℂ) (k : ℕ) (y : H → ℂ) :
    level v c k 0 y = cnorm (copies v c k) := by rw [level,partial_zero,Nat.sub_zero]

lemma level_top (v : I → H → ℂ) (c : I → ℂ) (k : ℕ) (y : H → ℂ) :
    level v c k k y = ‖copies v c k ⬝ᵥ pw k y‖ := by rw [level,Nat.sub_self,partial_full]

lemma level_grow (v : I → H → ℂ) (c : I → ℂ)
    (hj : j ≤ n) (hn : n ≤ k) (hy : cnorm y ≤ M) :
    level v c k n y ≤ level v c k j y * M^(n-j) := by
  have hM := (cnorm_nn _).trans hy
  induction n, hj using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hs : level v c k (n+1) y ≤ level v c k n y * cnorm y := by
      unfold level
      rw [show k-n = k-(n+1)+1 by omega]
      exact partial_step _ _ _ _ _
    rw [show n+1-j = n-j+1 by omega,pow_succ,← mul_assoc]
    exact hs.trans (mul_le_mul (ih (by omega)) hy (cnorm_nn _) (mul_nonneg
      (level_nn _ _ _ _ _) (pow_nonneg hM _)))

theorem first_index (hM : 2 ≤ M) (ht : M^(t+2) ≤ 2^k)
    (hD : ∀ d ∈ D, cnorm d ≤ M) (hz : z ∈ D)
    (hbase : cnorm (copies v c k) ≤ 1)
    (htop : 16^k < ‖copies v c k ⬝ᵥ pw k z‖) :
    ∃ b : ℕ, t+2 ≤ b ∧ b+t ≤ k ∧ (∃ y ∈ D, 4^k < level v c k b y) ∧
      ∀ i, i < b → ∀ y ∈ D, level v c k i y ≤ 4^k := by
  let P := fun i => ∃ y ∈ D, 4^k < level v c k i y
  have hPk : P k := by
    refine ⟨z,hz,?_⟩
    rw [level_top]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (by norm_num) (by norm_num) k) htop
  have hex : ∃ i, P i := ⟨k,hPk⟩
  let b := Nat.find hex
  have hbk : b ≤ k := Nat.find_min' hex hPk
  have hPb : P b := Nat.find_spec hex
  have hprev : ∀ i, i < b → ∀ y ∈ D, level v c k i y ≤ 4^k := by
    intro i hi y hy
    exact le_of_not_gt fun h => Nat.find_min hex hi ⟨y,hy,h⟩
  have hm : 1 ≤ M := by linarith only [hM]
  have htb : t+2 ≤ b := by
    obtain ⟨y,hy,hy'⟩ := hPb
    by_contra! hh
    apply hy'.not_ge
    have h := level_grow v c (j := 0) (Nat.zero_le b) hbk (hD _ hy)
    rw [level_zero,Nat.sub_zero] at h
    calc
      _ ≤ M^b := h.trans (mul_le_of_le_one_left (pow_nonneg (by linarith only [hm]) _) hbase)
      _ ≤ M^(t+2) := pow_le_pow_right₀ hm hh.le
      _ ≤ 2^k := ht
      _ ≤ 4^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine ⟨b,htb,?_,hPb,hprev⟩
  by_contra! hh
  apply htop.not_ge
  rw [← level_top]
  calc
    _ ≤ level v c k (b-1) z * M^(k-(b-1)) := level_grow _ _ (by omega) (le_refl _) (hD _ hz)
    _ ≤ 4^k * 2^k := mul_le_mul (hprev _ (by omega) _ hz)
      ((pow_le_pow_right₀ hm (by omega : k-(b-1) ≤ t+2)).trans ht)
      (pow_nonneg (by linarith only [hm]) _) (by positivity)
    _ ≤ 16^k := by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _


def PeakWitness (v : I → H → ℂ) (ε : ℝ) (y o : H → ℂ) : Prop :=
  ∃ x : H → ℂ, cnorm x ≤ 1 ∧ x ⬝ᵥ y = 1 ∧
    y-o = (((1/8:ℝ)/cnorm x:ℝ):ℂ) • star x ∧
    ∃ d : I → ℂ, cnorm (mix d (fun i => pair (v i) (v i)) - pair x x) ≤ ε

lemma peak_witness {b : ℕ} {o : H → ℂ}
    (hM : 2 ≤ M) (he : 0 ≤ ε) (hε : 64*(1+M)^2 ≤ ε^2 * (t+1:ℝ))
    (hb : t+2 ≤ b) (hb' : b+t ≤ k) (hy : cnorm y ≤ M) (hyo : cnorm (y-o) ≤ 1/8)
    (hpos : 4^k < level v c k b y)
    (hmax : ∀ z, cnorm (z-o) ≤ 1/8 → level v c k b z ≤ level v c k b y)
    (hprev : ∀ i, i < b → level v c k i y ≤ 4^k) :
    PeakWitness v ε y o := by
  let r := level v c k b y
  have hr : 0 < r := lt_trans (by positivity) hpos
  let n := k-b
  let j := b-2
  have hn : t ≤ n := by unfold n; omega
  have hj : t ≤ j := by unfold j; omega
  have hj' : j+2 = b := by unfold j; omega
  apply peak_data (v := v) (c := fun i => (r:ℂ)⁻¹ * c i) (n := n) (j := j) hM he _ _ hy hyo
  · rw [normalized_partial _ _ hr,hj']
    exact div_self hr.ne'
  · intro z hz
    rw [normalized_partial _ _ hr,hj',div_le_iff₀ hr,one_mul]
    exact hmax z hz
  · rw [normalized_partial _ _ hr,div_le_iff₀ hr,one_mul,
      show n+1 = k-(j+1) by unfold n; omega]
    exact (hprev _ (by omega : j+1 < b)).trans hpos.le
  · rw [normalized_partial _ _ hr,div_le_iff₀ hr,one_mul,
      show n+2 = k-j by unfold n; omega]
    exact (hprev _ (by omega : j < b)).trans hpos.le
  · exact hε.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hj 1)
      (sq_nonneg _))
  exact le_trans (by nlinarith only [hM] : (4:ℝ) ≤ 64*(1+M)^2) (hε.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hn 1) (sq_nonneg _)))

/-- The input required on the empirical body before adjoining the distinguished point. -/
def Raw (D : Set (H → ℂ)) (L k : ℕ) (v : I → H → ℂ) (c : I → ℂ) :=
  ∀ j, j ≤ k → ∀ y ∈ thick L D, level v c k j y ≤ 4^k

theorem first_crossing (hM : 2 ≤ M) (ht : M^(t+2) ≤ 2^k)
    (he : 0 ≤ ε) (hε : 64*(1+M)^2 ≤ ε^2 * (t+1:ℝ))
    (hL : 0 < (L:ℝ)) (hML : 128*M^2 ≤ L)
    (hcompact : IsCompact D) (hD : ∀ d ∈ D, cnorm d ≤ M-1)
    (hz : cnorm z ≤ M-1) (hbase : cnorm (copies v c k) ≤ 1)
    (hraw : Raw D L k v c) (htop : 16^k < ‖copies v c k ⬝ᵥ pw k z‖) :
    ∃ x : H → ℂ, cnorm x ≤ 1 ∧ 1/2 ≤ (x ⬝ᵥ z).re ∧
      (∀ d ∈ D, (x ⬝ᵥ d).re ≤ 2) ∧
      ∃ d : I → ℂ, cnorm (mix d (fun i => pair (v i) (v i)) - pair x x) ≤ ε := by
  let E := insert z D
  have hE : ∀ d ∈ E, cnorm d ≤ M-1 := by
    rintro d (rfl|hd)
    · exact hz
    exact hD _ hd
  have hzE : z ∈ E := Set.mem_insert _ _
  have hthick := compact_thick L (hcompact.insert z)
  have hzT : z ∈ thick L E := thick_self hL hzE
  obtain ⟨b,hb,hb',⟨q,hq,hq'⟩,hprev⟩ :=
    first_index hM ht (fun _ => thick_bound hL hE) hzT hbase htop
  have hcont : Continuous (level v c k b) := continuous_cnorm.comp (continuous_partial _ _ _ _)
  obtain ⟨y,hy,hmax⟩ := hthick.exists_isMaxOn ⟨z,hzT⟩ hcont.continuousOn
  have hpos := hq'.trans_le (hmax hq)
  have hp : ∀ a : Fin L → H → ℂ, (∀ i, a i ∈ E) → cnorm (y-avg a) ≤ 1/8 →
      PeakWitness v ε y (avg a) := fun a ha ho =>
    peak_witness hM he hε hb hb' (thick_bound hL hE hy) ho hpos
      (fun _ h => hmax ⟨a,ha,h⟩) (fun i hi => hprev i hi _ hy)
  have hf : ∀ a : Fin L → H → ℂ, (∀ i, a i ∈ E) → 1/8 ≤ cnorm (y-avg a) := by
    intro a ha
    by_contra! h
    obtain ⟨x,_,hx,hr,_⟩ := hp a ha h.le
    exact h.ne (radial_size hx hr)
  obtain ⟨a,ha,ho⟩ := hy
  obtain ⟨x,hu,hx,hr,hxx⟩ := hp a ha ho
  obtain ⟨hlo,hhi⟩ := empirical_support hL hML hE ha hu hx hr hf
  refine ⟨x,hu,?_,fun d hd => hhi d (Set.mem_insert_of_mem _ hd),hxx⟩
  by_contra! h
  have haD : ∀ i, a i ∈ D := by
    intro i
    rcases Set.mem_insert_iff.mp (ha i) with hi|hi
    · exact False.elim (h.not_ge (hi ▸ hlo i))
    exact hi
  exact hpos.not_ge (hraw _ (by omega) _ ⟨a,haD,ho⟩)

end LogRank.ScaleTransfer.Coord
