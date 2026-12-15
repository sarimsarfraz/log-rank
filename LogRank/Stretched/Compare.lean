module
public import LogRank.Stretched.Symmetry
public import LogRank.Stretched.Square
public import LogRank.Stretched.Neighbors
public import LogRank.Stretched.Lower
public import LogRank.Stretched.Select
public import LogRank.CheapBranch
public import LogRank.GroupFusion.Phase

/-! Connecting the lower and upper estimates for the polynomial square. -/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

theorem convolution (h : Scale d D (Fintype.card I) K L)
    (hs : small η K d) (hb : ShortBound η K d)
    (hg : (η.walk (Fintype.card I)).E (Rows.gap η (Fintype.card I)) ≤
      exp (-40*(D:ℝ)^2))
    (σ : G → ℂ) (hu : ∀ a, ‖σ a‖ = 1) :
    exp (-30*(D:ℝ)^2) ≤ ∑ z, ‖convSq (fun a => (η a : ℂ)*σ a) z‖ := by
  have hw := short_to_weak hb
  refine compare_squares h hs hb σ hu fun χ => ?_
  exact square_upper h σ χ hu χ.norm_apply χ.map_add_eq_mul hg
    (rare_collision h hs hw) (few_J h hs hw (erase_law η I))
    (neighbors η L) (neighbors_eq η L) (neighbors_card η L) (neighbors_miss h hs hw)

theorem threshold_of_short (hd : 1 ≤ d) (hD : D = 10^9*d)
    (hk : 1 ≤ K) (hK : 10^15*(D:ℝ)^3 ≤ log K)
    (hshort : ∀ (G : Type) [Fintype G] [AddCommGroup G] (η : Law G)
      (S : Finset G), 1000 ≤ log K → (d:ℝ) + 1 ≤ log K →
      (∀ a, 0 < η a → a ∈ S) → (S.card:ℝ) ≤ K^d → NoFold η S K → ShortBound η K d) :
    Threshold d K (exp (-30*(D:ℝ)^2)) := by
  intro A _ _ a S hsum hsup hcard hnf
  let p : Law A := ⟨fun i => ‖a i‖,fun _ => norm_nonneg _,hsum⟩
  have hs (i) : 0 < p i → i ∈ S := fun hi => (hsup i).mpr (norm_pos_iff.mp hi)
  have hsmall : small p K d := by
    exact le_trans (Nat.cast_le.mpr (card_le_card
      (fun i hi => hs i (mem_filter.mp hi).2))) hcard
  obtain ⟨n,h,hg⟩ := select_scale hd hD hk hK hs hcard hnf
  have hb := hshort A p S h.logK h.entropy_size hs hcard hnf
  have hn : Scale d D (Fintype.card (Fin n)) K (10^4*(D:ℝ)^3) := by
    rwa [Fintype.card_fin]
  have hg' : (p.walk (Fintype.card (Fin n))).E (Rows.gap p (Fintype.card (Fin n))) ≤
      exp (-40*(D:ℝ)^2) := by rwa [Fintype.card_fin]
  have hσ (x : A) : (p x : ℂ)*GroupFusion.phase (a x) = a x := by
    rw [← Complex.real_smul]
    exact GroupFusion.phase_recover _
  have hb' := convolution hn hsmall hb hg' (fun x => GroupFusion.phase (a x))
    (fun x => GroupFusion.phase_unit _)
  simpa only [hσ] using hb'

end LogRank.Stretched
