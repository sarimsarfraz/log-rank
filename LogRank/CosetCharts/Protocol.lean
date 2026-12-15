module

public import LogRank.CosetCharts.Product
public import LogRank.CosetCharts.Cosets
public import LogRank.Composition.Protocol

/-!
# Communication via the common parametrization
-/

@[expose] public section
noncomputable section
namespace LogRank.CosetCharts
open GroupEntropy Interaction.Clifford Chief Charts Coordinate AltSlots Finset Module
open scoped Classical Matrix

variable {G H Λ Γ ι κ : Type} [Group G] [Group H] [Group Λ] [Group Γ]
  [Fintype ι] [DecidableEq ι] {r c b : ℕ} {B : ℝ}

open Real
variable [Fintype G]

theorem Single.toAdmit (h : Single G r c B) : Admit G r (c+2) (max B 36) := by
  obtain ⟨M,hm,hi⟩ := h
  exact Admit.of_index (Composition.to_profile hm (le_max_left _ _) (le_max_right _ _)) hi

theorem Tower.toAdmit (h : Tower G r c B) : Admit G r (c+2) (max B 36) := by
  obtain ⟨n,K,hn,h₀,hs⟩ := h
  have h' := ascend (K := K) (n := n) h₀.toAdmit hs
  rw [hn] at h'
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  exact h'.push e.toMonoidHom e.surjective

theorem Factor.toAdmit (h : Factor G r c B) : Admit G r (c+2) (max B 36) :=
  h.elim Single.toAdmit Tower.toAdmit

lemma distortion (hr : 0 < r) :
    max (B^5668) (Composition.cost (r^c*r^c)) ≤ cost r c B := by
  apply max_le_max le_rfl
  unfold Composition.cost
  rw [exp_le_exp,mul_assoc]
  refine mul_le_mul_of_nonneg_left (Charts.distort ?_ ?_ ?_ ?_) (by norm_num)
  · exact le_trans (by norm_num) (TwoThirds.half_le_log (by positivity))
  · exact le_trans (by norm_num) (TwoThirds.half_le_log hr)
  · exact le_add_of_nonneg_left (by positivity)
  · push_cast
    rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),log_pow,
      log_mul (by norm_num) (by positivity)]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      log_natCast_nonneg r]

theorem communicate (hp : Profile G (max B 36)) (f : G → Bool) (hr : (productMatrix f).rank ≤ r) :
    ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ max (B^5668) (Composition.cost r) := by
  have h := (Products.rank_pos f).trans_le hr
  have hL : 36 ≤ (Layers.L r)^40 := le_trans (by norm_num) (Composition.threshold_large h)
  rcases le_total B ((Layers.L r)^40) with hb|hb
  · obtain ⟨k,hk,hc⟩ := Composition.communicate_small
      (hp.mono (max_le hb hL)) f hr id id
    exact ⟨k,hk,le_max_of_le_right hc⟩
  rw [max_eq_left (hL.trans hb)] at hp
  obtain ⟨k,hk,hc⟩ := Composition.communicate hp f hr id id
  exact ⟨k,hk,hc.trans (Composition.transfer h)⟩

/-- For the sign representation of degree ≤ r the common chart gives a new
multiplication matrix of rank ≤ r^(2c). Private inputs can then be lifted
separately. -/
theorem Admit.protocol_of_table {A : Type} [Fintype A] (P : Table G A) (h : Admit G r c (max B 36)) (f : G → Bool)
    (hr : (productMatrix f).rank ≤ r) {X Y : Type} (x : X → G) (y : Y → G) :
    ∃ k : ℕ, Protocol (fun i j => f (x i * y j)) k ∧ (k:ℝ) ≤ cost r c B := by
  obtain ⟨Λ,_,_,a,ha,hp,hw⟩ := h
  let U := Charts.model P f
  have hd := (Charts.degree P f).trans hr
  have hu : Width (U.mat ∘ a) (r^c) := width_mono (hw _ U hd)
    (pow_le_pow_left₀ (Nat.zero_le _) hd c)
  obtain ⟨k,hk,hc⟩ := communicate (profile_prod hp hp) (Charts.pull f a a)
    (Charts.pull_rank U.mat (Charts.in_model P f) hu hu)
  exact ⟨k,Charts.private_protocol f ha ha x y hk,
    hc.trans (distortion ((Products.rank_pos f).trans_le hr))⟩

theorem Admit.protocol (h : Admit G r c (max B 36)) (f : G → Bool)
    (hr : (productMatrix f).rank ≤ r) {X Y : Type} (x : X → G) (y : Y → G) :
    ∃ k : ℕ, Protocol (fun i j => f (x i * y j)) k ∧ (k:ℝ) ≤ cost r c B :=
  Admit.protocol_of_table (unitaryTable G) h f hr x y

theorem product_two_thirds : ProductTwoThirds := by
  intro I _ _ S _ _ c B f h
  exact (Admit.pi (fun i => (h i).toAdmit)).protocol f le_rfl id id

theorem split_two_thirds : SplitTwoThirds := by
  intro G _ _ I _ _ S _ _ p T h c B f ht hs
  have h₁ := Admit.pi (fun i => (hs i).toAdmit)
  have h₂ : Admit T (productMatrix f).rank 2 (max B 36) :=
    Admit.of_profile (Composition.to_profile ht (le_max_left _ _) (le_max_right _ _))
  exact (h₁.cover h₂ p T.subtype h).protocol f le_rfl id id

#print axioms Admit.protocol
#print axioms product_two_thirds
#print axioms split_two_thirds

end LogRank.CosetCharts
