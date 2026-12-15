module
public import LogRank.CharacterMonoid.Pay
public import LogRank.MonoidRows.Rows

/-!
# Separation of shifted laws and deterministic recovery

Everything here is finite. The decoder is chosen from a list of
low-cost inputs, which contains at most one candidate per output.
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

variable {M : Type} [Fintype M] [AddCommMonoid M]

lemma aff_le {w : Law M} {a b : M} {c : M → ℝ} (hbig : 1000 ≤ K)
    (h : Pays w a b c) (hne : a ≠ b) (hc : w.E c ≤ (K^78)⁻¹) :
    aff (shift w a) (shift w b) ≤ exp (-log K/10) := by
  have hk : 1 ≤ K := by linarith
  have hp : 0 < K := zero_lt_one.trans_le hk
  have h₁ := (h.separation hne).trans ((mul_le_mul_of_nonneg_left hc (by norm_num)).trans
    (scale_inv (a:=2) hk (by linarith only [hbig]) (by decide)))
  have h₂ : aff (shift w a) (shift w b) ≤ K⁻¹ := by
    rw [← inv_pow] at h₁
    exact le_of_sq_le_sq h₁ (by positivity)
  refine h₂.trans ?_
  rw [← exp_log hp,log_exp,← exp_neg]
  exact exp_le_exp.mpr (by linarith only [log_nonneg hk])

lemma recover {η w : Law M} {F : Finset M} (hbig : 1000 ≤ K)
    (hf : η.prob (fun a => a ∉ F) ≤ (K^500)⁻¹)
    (hc : ∀ a ∈ F, ∃ c, Pays w a a c ∧ w.E c ≤ (K^78)⁻¹) :
    ∃ dec : M → M → M,
      η.E (fun a => w.prob (fun x => dec a (a+x) ≠ x)) ≤ K ^ (-(8:ℝ)) := by
  have hk : 1 ≤ K := by linarith
  have hp : 0 < K := zero_lt_one.trans_le hk
  have all (a : M) : ∃ d : M → M, w.prob (fun x => d (a+x) ≠ x) ≤
      (if a ∉ F then 1 else 0) + 2*(K^78)⁻¹ := by
    by_cases ha : a ∈ F
    · obtain ⟨c,hc,hc'⟩ := hc a ha
      obtain ⟨d,hd⟩ := hc.decode
      rw [ite_eq_right (not_not.mpr ha),zero_add]
      exact ⟨d,hd.trans (mul_le_mul_of_nonneg_left hc' (by norm_num))⟩
    rw [ite_eq_left ha]
    exact ⟨id,(w.prob_le_one _).trans (le_add_of_nonneg_right (by positivity))⟩
  choose dec hdec using all
  refine ⟨dec,(η.E_mono (fun a _ => hdec a)).trans ?_⟩
  rw [Law.E_add,Law.E_const]
  have he : η.E (fun a => if a ∉ F then 1 else 0) = η.prob (fun a => a ∉ F) := by
    rw [Law.prob_E]
    exact η.E_congr fun a _ => by by_cases ha : a ∈ F <;> simp [ha]
  rw [he,show K ^ (-(8:ℝ)) = (K^8)⁻¹ by simp]
  linarith only [hf,inv_mono hk (show 78 ≤ 500 by decide),
    scale_inv (a:=8) (b:=78) hk (show 3 ≤ K by linarith only [hbig]) (by decide)]

namespace Data
variable (h : Data P μ S r K) [Fact (Sections.Small G (K^7))]
include h

theorem grid {ν : Law (Key P)} (hν : StepLaw P μ ν) (hn : (n:ℝ) ≤ K^3) :
    ∃ F : Finset (Key P), (letters P μ).prob (fun x => x ∉ F) ≤ (K^500)⁻¹ ∧
      ∀ x ∈ F, ∀ y ∈ F, ∃ c, Pays (walk ν n) x y c ∧ (walk ν n).E c ≤ (K^78)⁻¹ := by
  obtain ⟨H,hh⟩ := preferred_exists _ h.hk (h.noise_entropy hν hn)
  obtain ⟨F,hf,hm⟩ := h.select H (hh.1.trans (pow_le_pow_right₀ h.hk (by decide)))
  refine ⟨F.image letter,?_,?_⟩
  · rw [letters,Stretched.prob_push]
    exact (μ.prob_mono fun _ ha hh => ha (mem_image_of_mem _ hh)).trans hm
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact h.pay hν hn hh hf ha hb

theorem separated : Separated (letters P μ) K := by
  intro t _ ht
  obtain ⟨F,hf,hc⟩ := h.grid (Or.inr rfl) ht
  refine ⟨F,?_,?_⟩
  · rw [show K ^ (-(5:ℝ)) = (K^5)⁻¹ by simp]
    exact hf.trans (inv_mono h.hk (by decide))
  intro a ha b hb hne
  obtain ⟨c,hc,hc'⟩ := hc a ha b hb
  exact aff_le h.big hc hne hc'

theorem decoder : MonoidRows.Decoder (letters P μ) K := by
  intro n hn
  obtain ⟨F,hf,hc⟩ := h.grid (Or.inl rfl)
    (hn.trans (pow_le_pow_right₀ h.hk (show 2 ≤ 3 by decide)))
  exact recover h.big hf fun a ha => hc a ha a ha

end Data
end LogRank.CharacterMonoid
