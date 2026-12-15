module
public import LogRank.PPTSim.Diagonal

/-! A summable comparison weight from decreasing probability ranks, including ties. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sim
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


def position (w : X → ℝ) (S : Finset X) (x : X) : ℝ :=
  ((S.filter (fun y => w x ≤ w y)).card : ℝ)

def code (r : ℝ) := 1/(r*(r+1))

omit [Fintype X] in
lemma pos_one (w : X → ℝ) {S : Finset X} {x : X} (hx : x ∈ S) :
    1 ≤ position w S x :=
  Nat.one_le_cast.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩)

omit [Fintype X] in
lemma pos_mono (w : X → ℝ) {S T : Finset X} (h : S ⊆ T) (x : X) :
    position w S x ≤ position w T x :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

lemma code_anti {r t : ℝ} (hr : 1 ≤ r) (h : r ≤ t) : code t ≤ code r :=
  one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)

omit [Fintype X] in
lemma kraft (w : X → ℝ) (S : Finset X) :
    ∑ x ∈ S, code (position w S x) ≤ 1-1/(S.card+1:ℝ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image w h
    have e : position w S i = S.card := by
      rw [position,filter_eq_self.mpr hmin]
    have hh : ∑ x ∈ S.erase i, code (position w S x) ≤ 1-1/((S.erase i).card+1:ℝ) := by
      refine le_trans ?_ (ih (S.erase i) (erase_ssubset hi))
      exact sum_le_sum fun x hx => code_anti (pos_one w hx) (pos_mono w (erase_subset _ _) x)
    have he : ((S.erase i).card+1:ℝ) = S.card := by
      exact_mod_cast card_erase_add_one hi
    have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    rw [he] at hh
    rw [← add_sum_erase _ _ hi,e]
    refine (add_le_add le_rfl hh).trans_eq ?_
    unfold code
    field_simp
    ring

def rankOf (μ : Law X) (x : X) := position μ univ x

def expectedLogRank (μ : Law X) := μ.E fun x => log (rankOf μ x)

lemma rank_ge (μ : Law X) (x : X) : 1 ≤ rankOf μ x := pos_one μ (mem_univ x)

lemma entropy_rank (μ : Law X) : μ.H ≤ 2*expectedLogRank μ + log 2 := by
  have hp (x : X) : 0 < rankOf μ x := zero_lt_one.trans_le (rank_ge μ x)
  have hc (x : X) : 0 < code (rankOf μ x) := by have := hp x; unfold code; positivity
  have h := μ.kl_nonneg (fun x => code (rankOf μ x)) (fun x => (hc x).le)
    (fun x _ => hc x) ((kraft μ univ).trans (sub_le_self _ (by positivity)))
  have hh : μ.E (fun x => log (code (rankOf μ x))) ≥
      μ.E (fun x => -(2*log (rankOf μ x)+log 2)) := by
    refine μ.E_mono fun x _ => ?_
    have hr := hp x
    rw [code,one_div,log_inv,log_mul hr.ne' (by positivity),neg_le_neg_iff]
    have he := log_le_log (by positivity : 0 < rankOf μ x+1)
      (show rankOf μ x+1 ≤ 2*rankOf μ x by linarith only [rank_ge μ x])
    rw [log_mul (by norm_num) hr.ne'] at he
    linarith
  have he : μ.E (fun x => -(2*log (rankOf μ x)+log 2)) = -(2*expectedLogRank μ + log 2) := by
    rw [show (fun x => -(2*log (rankOf μ x)+log 2)) =
        (fun x => (-1)*(2*log (rankOf μ x)+log 2)) by ext; ring,
      Law.E_mul_left,Law.E_add,Law.E_mul_left,Law.E_const,neg_one_mul]
    rfl
  rw [Law.E_sub,μ.E_log] at h
  linarith only [h,hh,he]

lemma log_rank_lower (μ : Law X) (hμ : ∀ x, μ x ≤ 1/2) :
    log 2 ≤ 2*expectedLogRank μ := by
  obtain ⟨x,_⟩ := μ.exists_pos
  obtain ⟨i,_,hi⟩ := univ.exists_max_image μ.mass (show (univ : Finset X).Nonempty from
    ⟨x,mem_univ x⟩)
  have hh : μ.E (fun j => log 2 - if i = j then log 2 else 0) ≤ expectedLogRank μ := by
    refine μ.E_mono fun j _ => ?_
    by_cases he : i = j
    · rw [ite_eq_left he,sub_self]
      exact log_nonneg (rank_ge _ _)
    have hr : 2 ≤ rankOf μ j := by
      unfold rankOf position
      have hw : 1 < (univ.filter (fun k => μ j ≤ μ k)).card :=
        one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi j (mem_univ j)⟩,
          j,mem_filter.mpr ⟨mem_univ _,le_rfl⟩,he⟩
      exact_mod_cast (show 2 ≤ _ from hw)
    rw [ite_eq_right he,sub_zero]
    exact log_le_log (by norm_num) hr
  rw [Law.E_sub,Law.E_const] at hh
  simp only [Law.E,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (hμ i)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

lemma entropy_rank_bound (μ : Law X) (hμ : ∀ x, μ x ≤ 1/2) :
    μ.H ≤ 4*expectedLogRank μ := by
  linarith only [entropy_rank μ,log_rank_lower μ hμ]

end LogRank.PPT.Sim
