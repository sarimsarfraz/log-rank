module
public import LogRank.TangentCoarse.Threshold

/-!
# Small and moderate factors under sums, products and powers
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter
variable {t : Tools} {w : Base t} {f g : Plan t → ℝ} {k : Plan t → ℕ} {a : ℝ}

namespace Poly

lemma agree (h : Poly w f) (e : ∀ᶠ p in high t, f p = g p) : Poly w g :=
  h.le ((h.nn.and e).mono fun _ hh => hh.1.trans_eq hh.2)
    (e.mono fun _ he => he.ge)

lemma sigma : Poly (trialBase t) (fun p => 1 / p.σ) := by
  refine (basic _).below (fun p => div_nonneg zero_le_one p.hσ.le) ?_
  exact fun p => le_add_of_nonneg_left (add_nonneg (zero_le_one.trans p.small_one) p.logM_nn)

lemma logM : Poly (trialBase t) (fun p => log p.m₀) := by
  refine (basic _).below Plan.logM_nn ?_
  intro p
  have hs := p.hσ
  exact (le_add_of_nonneg_left (zero_le_one.trans p.small_one)).trans
    (le_add_of_nonneg_right (by positivity))

lemma loglog : Poly (seedBase t) (fun p => log (2+log p.K)) := by
  refine (basic _).below Plan.loglog_nn ?_
  intro p
  exact (le_add_of_nonneg_left p.d0.le).trans (le_add_of_nonneg_right p.logδ_nn)

lemma dim : Poly (arityBase t) (fun p => p.D) :=
  (basic _).below (fun p => p.d0.le) (fun _ => le_add_of_nonneg_left (by norm_num))

end Poly

namespace Factor

lemma pos (h : Factor w f) : ∀ᶠ p in high t, 0 < f p :=
  h.ge.mono fun _ hh => zero_lt_one.trans_le hh

lemma cnst (w : Base t) (ha : 1 ≤ a) : Factor w (fun _ => a) :=
  (Poly.cnst w (zero_le_one.trans ha)).factor (Eventually.of_forall fun _ => ha)

lemma le (h : Factor w g) (hf : ∀ᶠ p in high t, 1 ≤ f p)
    (hle : ∀ᶠ p in high t, f p ≤ g p) : Factor w f :=
  ⟨hf,h.cost.le (hf.mono fun _ hh => log_nonneg hh)
    ((hf.and hle).mono fun _ hh => log_le_log (zero_lt_one.trans_le hh.1) hh.2)⟩

lemma below (h : Factor w g) (hf : ∀ p, 1 ≤ f p) (hle : ∀ p, f p ≤ g p) : Factor w f :=
  h.le (Eventually.of_forall hf) (Eventually.of_forall hle)

lemma agree (h : Factor w f) (e : ∀ᶠ p in high t, f p = g p) : Factor w g :=
  h.le ((h.ge.and e).mono fun _ hh => hh.1.trans_eq hh.2)
    (e.mono fun _ he => he.ge)

lemma mul (h : Factor w f) (g' : Factor w g) : Factor w (fun p => f p * g p) := by
  refine ⟨(h.ge.and g'.ge).mono fun _ hh => one_le_mul_of_one_le_of_one_le hh.1 hh.2,?_⟩
  exact (h.cost.add g'.cost).agree ((h.pos.and g'.pos).mono fun _ hh =>
    (log_mul hh.1.ne' hh.2.ne').symm)

lemma add (h : Factor w f) (g' : Factor w g) : Factor w (fun p => f p + g p) := by
  refine ((cnst w (by norm_num : (1:ℝ) ≤ 2)).mul (h.mul g')).le
    ((h.ge.and g'.pos).mono fun _ hh => hh.1.trans (le_add_of_nonneg_right hh.2.le)) ?_
  filter_upwards [h.ge,g'.ge] with p hf hg
  linarith only [le_mul_of_one_le_left (zero_le_one.trans hg) hf,
    le_mul_of_one_le_right (zero_le_one.trans hf) hg]

lemma ceil (h : Factor w f) : Factor w (fun p => (⌈f p⌉₊:ℝ)) :=
  (h.add (cnst w le_rfl)).le (h.ge.mono fun _ hh => hh.trans (Nat.le_ceil _))
    (h.pos.mono fun _ hh => (Nat.ceil_lt_add_one hh.le).le)

lemma power (h : Factor w f) (hk : Poly w (fun p => (k p:ℝ))) : Factor w (fun p => f p ^ k p) :=
  ⟨h.ge.mono fun _ hh => one_le_pow₀ hh,by simpa only [log_pow] using hk.mul h.cost⟩

lemma pow (h : Factor w f) (n : ℕ) : Factor w (fun p => f p ^ n) :=
  h.power (k := fun _ => n) (Poly.cnst w (by positivity))

lemma rpow (h : Factor w f) (hg : Poly w g) : Factor w (fun p => f p ^ g p) :=
  ⟨(h.ge.and hg.nn).mono fun _ hh => one_le_rpow hh.1 hh.2,
    (hg.mul h.cost).agree (h.pos.mono fun p hh => (log_rpow hh (g p)).symm)⟩

lemma big (h : SmallCost f) : Moderate f := ⟨h.ge,h.cost.big⟩

lemma fit (h : SmallCost f) (ha : 0 < a) : ∀ᶠ p in high t, f p ≤ (p.m₀:ℝ)^a := by
  filter_upwards [(h.cost.div ha.le).first,h.pos] with p hh hp
  rw [← log_le_log_iff hp (rpow_pos_of_pos (zero_lt_one.trans_le p.m1) _),
    log_rpow (zero_lt_one.trans_le p.m1),mul_comm]
  exact (div_le_iff₀ ha).mp hh

lemma fit_one (h : SmallCost f) : ∀ᶠ p in high t, f p ≤ (p.m₀:ℝ) := by
  simpa only [rpow_one] using h.fit zero_lt_one

lemma tiny (h : Moderate f) : ∀ᶠ p in high t, f p*TangentCoarse.tiny p.K p.σ ≤ 1 := by
  have hh := (((Poly.cnst _ (by norm_num : (0:ℝ) ≤ 10^5)).mul h.cost).mul Poly.sigma).second
  filter_upwards [hh,h.pos] with p hl hp
  rw [TangentCoarse.tiny,neg_div,rpow_neg p.k0.le,← div_eq_mul_inv,
    div_le_one (rpow_pos_of_pos p.k0 _),← log_le_log_iff hp (rpow_pos_of_pos p.k0 _),
    log_rpow p.k0]
  have hs := p.hσ
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hs] at hl
  linarith only [hl]

end Factor

lemma high_first (t : Tools) (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ p in high t, a ≤ log p.m₀ :=
  (Poly.cnst _ ha).first

lemma high_slack (t : Tools) : ∀ᶠ p in high t, Slack p.K p.σ := by
  filter_upwards [((Poly.cnst _ (by norm_num : (0:ℝ) ≤ 10^15)).mul Poly.sigma).second]
    with p hp
  exact ⟨p.hk,p.hσ,p.σ_le,by simpa only [← mul_div_assoc,mul_one] using hp⟩

end LogRank.TangentCoarse

