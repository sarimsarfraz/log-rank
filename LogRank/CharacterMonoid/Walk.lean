module
public import LogRank.CharacterMonoid.Tests

/-!
# Long ordinary and lazy products

In the induction the subgroup test may depend on the realized first
n summands. The last draw is independent. This gives a bound linear
in n without a union over the possible first n summands.
-/
@[expose] public section
noncomputable section
namespace LogRank.CharacterMonoid
open GroupEntropy Interaction Finset
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
open Entropy Tensor Real
open scoped Classical
variable {r n : ℕ} {K : ℝ} {S : Finset A} {μ : Law A} {H : Subgroup G}

open Key MonoidHeat

variable {ν : Law (Key P)}

def StepLaw (P : Table G A) (μ : Law A) (ν : Law (Key P)) : Prop :=
  ν = letters P μ ∨ ν = lazyStep (letters P μ)

lemma H_walk {M : Type} [Fintype M] [AddCommMonoid M] (v : Law M) (n : ℕ) :
    (walk v n).H ≤ n * v.H := by
  have he := push_samples_sum v (Fin n)
  rw [Fintype.card_fin] at he
  rw [← he]
  refine (Law.H_push_le _ _).trans ?_
  have hh := Law.H_tensor (fun _ : Fin n => v)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.le

namespace Data

variable (h : Data P μ S r K)
include h

theorem noise_entropy (hν : StepLaw P μ ν) (hn : (n:ℝ) ≤ K^3) :
    (walk ν n).H ≤ K^6 := by
  let T : Finset (Key P) := insert 0 (S.image Key.letter)
  have hh : ∀ x, 0 < letters P μ x → x ∈ T := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (μ.push_pos_iff _ _).mp hx
    exact mem_insert_of_mem (mem_image_of_mem _ (h.supported _ ha))
  have hs : ∀ x, 0 < ν x → x ∈ T := by
    rcases hν with rfl|rfl
    · exact hh
    intro x hx
    by_cases hz : x = 0
    · exact hz ▸ mem_insert_self _ _
    apply hh
    simpa [lazyStep,Law.atom,hz] using hx
  have hc : T.card ≤ 2*r := by
    have ht := (card_insert_le (0:Key P) (S.image Key.letter)).trans
      (Nat.add_le_add_right (card_image_le.trans h.count) _)
    exact ht.trans (by have := h.rank; omega)
  have hl : ν.H ≤ K^3 := by
    obtain ⟨x,hx⟩ := ν.exists_pos
    have hr : 0 < r := h.rank
    refine ((ν.H_le_log_card T hs).trans
      (Solvable.log_mono_nat (card_pos.mpr ⟨x,hs _ hx⟩) hc)).trans ?_
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), h.small,
      one_le_pow₀ h.hk (n:=2),scaled (a:=2) (b:=3) h.hk
        (show 2 ≤ K by linarith only [h.big]) (by decide)]
  exact (H_walk ν n).trans ((mul_le_mul hn hl ν.H_nonneg (pow_nonneg h.pos.le _)).trans_eq
    (by ring))

variable [Fact (Sections.Small G (K^7))]

theorem step_law (hν : StepLaw P μ ν) (hH : log H.index ≤ K^300)
    (hn : (n:ℝ) ≤ K^3) {x : Key P} (hx : Good H r n x) :
    ν.prob (fun y => ¬ Good H r (n+1) (y+x)) ≤ (K^500)⁻¹ := by
  have hs := h.step hH hn hx
  rcases hν with rfl|rfl
  · exact hs
  rw [Law.prob_E,E_lazyStep,zero_add,ite_eq_right (not_not.mpr (hx.pad h.rank)),zero_add]
  rw [Law.prob_E] at hs
  exact (half_le_self (by rw [← Law.prob_E]; exact Law.prob_nn _ _)).trans hs

theorem walk_loss (hν : StepLaw P μ ν) (hH : log H.index ≤ K^300)
    (hn : (n:ℝ) ≤ K^3) :
    (walk ν n).prob (fun x => ¬ Good H r n x) ≤ n * (K^500)⁻¹ := by
  have hk := h.pos
  induction n with
  | zero =>
    rw [walk_zero,Law.prob_E,Law.atom_E]
    simp [good_zero]
  | succ n ih =>
    have hl : (n:ℝ) ≤ K^3 := le_trans (Nat.cast_le.mpr (Nat.le_succ _)) hn
    have hb (x : Key P) : ν.prob (fun y => ¬ Good H r (n+1) (y+x)) ≤
        (if ¬ Good H r n x then 1 else 0) + (K^500)⁻¹ := by
      by_cases hx : Good H r n x
      · simpa only [ite_eq_right (not_not.mpr hx),zero_add] using h.step_law hν hH hl hx
      rw [ite_eq_left hx]
      exact (ν.prob_le_one _).trans (le_add_of_nonneg_right (by positivity))
    rw [Law.prob_E,E_walk_succ,Law.E_comm]
    simp only [Law.prob_E] at hb
    refine ((walk ν n).E_mono (fun x _ => hb x)).trans ?_
    rw [Law.E_add,Law.E_const,Nat.cast_succ,add_mul,one_mul]
    simp only [Law.prob_E] at ih
    refine le_trans (add_le_add_left ((walk ν n).E_mono ?_) _) (add_le_add_left (ih hl) _)
    intro x _
    by_cases h : Good H r n x <;> simp [h]

theorem typical (hν : StepLaw P μ ν) (hH : log H.index ≤ K^300)
    (hn : (n:ℝ) ≤ K^3) :
    (walk ν n).prob (fun x => ¬ Good H r n x) ≤ (K^400)⁻¹ := by
  have hk := h.pos
  refine (h.walk_loss hν hH hn).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ h.hk (by decide)

theorem rare_bad (hn : (n:ℝ) ≤ K^3) :
    (walk (letters P μ) n).prob (fun w => w = bad) ≤ (K^400)⁻¹ := by
  have hh : log ((⊤ : Subgroup G).index:ℝ) ≤ K^300 := by
    simp only [Subgroup.index_top,Nat.cast_one,log_one]
    exact pow_nonneg h.pos.le _
  refine le_trans ((walk _ _).prob_mono ?_) (h.typical (Or.inl rfl) hh hn)
  rintro _ rfl ⟨a,he,_⟩
  exact bad_ne_letter he

end Data
end LogRank.CharacterMonoid
