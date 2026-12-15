module
public import LogRank.Park.Minimum

/-! Averaged sparsity against subgroups chosen using both inputs. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Family

variable (F : Family G)

def inc (p : Law G) := (p ⊛ p).H - p.H

def doubling := F.μ.E fun i => inc (F.P i)

def ProjectionEstimate (G : Type) [AddCommGroup G] [Fintype G] : Prop :=
  ∀ p : Law G, ∃ V : AddSubgroup G, (proj V p).H ≤ 12 * inc p ∧ size V ≤ 13 * p.H

variable {F} {r c : ℝ}

/-- Minimize one entropy before drawing the independent second index.
The subgroup from the doubling estimate is only used as a competitor. -/
lemma charge_one (hm : ProjectionEstimate G) (hs : F.Sparse r) (hr : 0 ≤ r)
    (hc : 0 < c) (p : Law G) :
    F.μ.E (fun j => inter p (F.P j)) ≤
      (r/c) * p.H + 12 * F.μ.E (fun j => inc (p ⊛ F.P j)) + 13*c*(p.H + F.h) := by
  obtain ⟨U,hu,hh⟩ := fixed_charge p c hc.le
  have h (j : F.I) :
      inter p (F.P j) ≤ hidden (F.P j) U + 12 * inc (p ⊛ F.P j) +
          13*c*(p.H + (F.P j).H) := by
    obtain ⟨V,hv,hw⟩ := hm (p ⊛ F.P j)
    have hl := hw.trans (mul_le_mul_of_nonneg_left (p.H_conv_le (F.P j)) (by norm_num))
    linarith only [hh (F.P j) V,hv,mul_le_mul_of_nonneg_left hl hc.le]
  have hU : F.μ.E (fun j => hidden (F.P j) U) ≤ r/c*p.H := by
    apply (hs U).trans
    have he := mul_le_mul_of_nonneg_left hu (div_nonneg hr hc.le)
    rwa [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at he
  refine (F.μ.E_mono (fun j _ => h j)).trans ?_
  simp only [E_add,E_mul_left,E_const]
  exact add_le_add (add_le_add hU le_rfl) le_rfl

theorem charge (hm : ProjectionEstimate G) (hs : F.Sparse r) (hr : 0 ≤ r)
    (hc : 0 < c) :
    F.e ≤ 12 * F.sums.doubling + (r/c + 26*c)*F.h := by
  have hh : F.sums.doubling =
      F.μ.E (fun i => F.μ.E (fun j => inc (F.P i ⊛ F.P j))) :=
    E_pair F.μ F.μ (fun x => inc (F.P x.1 ⊛ F.P x.2))
  rw [hh]
  refine (F.μ.E_mono (fun i _ => charge_one hm hs hr hc (F.P i))).trans_eq ?_
  simp only [E_add,E_mul_left,E_const,h]
  ring

end Family

end LogRank.Park
