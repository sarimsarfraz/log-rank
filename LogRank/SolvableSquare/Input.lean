module
public import LogRank.SolvableSquare.Cancel
public import LogRank.GroupFourier.Eigen
public import LogRank.GroupFourier.Rank
public import LogRank.Products.Rank
public import LogRank.Stretched.Tail

/-!
# Instantiating the monoid parameters from translation rank

One sign slice bounds eigenvalue orders and the active degree sum
bounds both support size and every active dimension.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

open Table Real

variable (P) (f : G → Bool) {d r : ℕ} {K : ℝ}

theorem parameters (hd : 1 ≤ d) (hk : 1 ≤ K)
    (hl : 10^15 * (10^9 * (d:ℝ))^3 ≤ log K)
    (hr : (r:ℝ) ≤ K^d) (hr' : 0 < r) :
    1000 ≤ log K ∧ 1000 ≤ K ∧ log r ≤ K^2 := by
  have hp : 0 < K := zero_lt_one.trans_le hk
  have hd' : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hd
  have h₁ : 1000 ≤ log K ∧ (d:ℝ) ≤ log K := by
    constructor <;> linarith only [hl,hd',le_self_pow₀ hd' (show 3 ≠ 0 by decide)]
  have h₂ := log_le_sub_one_of_pos hp
  refine ⟨h₁.1,by linarith only [h₁.1,h₂],?_⟩
  refine (log_le_log (by positivity) hr).trans ?_
  rw [log_pow,sq]
  exact mul_le_mul (by linarith only [h₁.2,h₂]) (by linarith only [h₂])
    (log_nonneg hk) hp.le

theorem from_sign (hr : (productMatrix f).rank ≤ r) (hd : 1 ≤ d) (hk : 1 ≤ K)
    (hl : 10^15 * (10^9 * (d:ℝ))^3 ≤ log K) (hb : (r:ℝ) ≤ K^d)
    (ht : P.DegreeNoFold (P.probability f) (P.active (value f)) (K^500) (K^500)⁻¹) :
    Data P (base P f) (P.active (value f)) r K := by
  have hr' := (Products.rank_pos f).trans_le hr
  obtain ⟨_,h₁,h₂⟩ := parameters hd hk hl hb hr'
  have hu := (P.degree_le_real_rank f).trans hr
  refine ⟨h₁,hr',h₂,?_,fun a ha => (P.active_iff f a).mpr ha.ne',?_,?_,ht⟩
  · refine le_trans ?_ hu
    simpa using sum_le_sum (s := P.active (value f)) fun a _ => P.pos a
  · exact fun a ha => (single_le_sum (f := P.dim) (fun _ _ => Nat.zero_le _) ha).trans hu
  intro a ha g z v hv he
  obtain ⟨hf,ho⟩ := P.eigen_order f a ha g z v hv he
  exact ⟨hf,ho.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))⟩

theorem law_small {S : Finset A} {μ : Law A} (h : Data P μ S r K) (hb : (r:ℝ) ≤ K^d) :
    Stretched.small (letters P μ) K d := by
  have he : (univ.filter fun a => 0 < letters P μ a) ⊆ S.image letter := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (μ.push_pos_iff _ _).mp (mem_filter.mp hx).2
    exact mem_image_of_mem _ (h.supported _ ha)
  exact (Nat.cast_le.mpr (((card_le_card he).trans card_image_le).trans h.count)).trans hb

end LogRank.SolvableSquare
