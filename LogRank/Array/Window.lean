module
public import LogRank.Array.Obstruction
public import LogRank.TwoThirds.Restriction
/-! Scalar arrays with complex phases, indexed by an arbitrary finite abelian group. -/
@[expose] public section
noncomputable section
namespace LogRank.Scalar
open Entropy Entropy.Law MonoidTest Finset Real
open scoped Classical ComplexConjugate

variable {A I : Type} [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I]
  {p μ : Law A} {σ : A → ℂ} {d D n : ℕ} {K L : ℝ}

open MarkedRows

theorem lower (h : Scale d D (Fintype.card I) K L)
    (hh : log K ≤ 10^20*(D:ℝ)^3) (hp : Stretched.small p K d)
    (ht : Balance.Stable p d K L) (hu : ∀ a, ‖σ a‖ = 1) :
    exp (-20*L) < residualSum p σ := by
  by_contra! hc
  have hself : Balance.Close p p L :=
    ⟨fun _ => Iff.rfl,fun a => le_mul_of_one_le_left (p.nn a) (one_le_exp_iff.mpr h.Lpos.le)⟩
  obtain ⟨hshort,hdec⟩ := ht p hself
  obtain ⟨B,hB⟩ := pair_list h.hd h.hD h.hK h.hk hp hshort hdec
  obtain ⟨μ,V,hμ,hv,he⟩ := Balance.factor h hh hp ht
  obtain ⟨C,hC⟩ := lists_of_small h hμ hB hu hc hv he
  obtain ⟨hb,hd⟩ := ht μ hμ
  obtain ⟨book,hbook⟩ := good_book h (hμ.small hp) hb
  obtain ⟨E⟩ := MarkedPoly.scene_exists h hh (hμ.small hp) (MonoidRows.short_to_weak hb) hd hbook
  exact obstruction h E hu hC

theorem window (hd : 1 ≤ d) (hD : D = 10^11*d)
    (hk : 1 ≤ K) (hl : 10^15*(D:ℝ)^2 ≤ log K) (hh : log K ≤ 10^20*(D:ℝ)^3)
    (a : A → ℂ) (S : Finset A) (hsum : (∑ s, ‖a s‖) = 1)
    (hsup : ∀ s, s ∈ S ↔ a s ≠ 0) (hcard : (S.card:ℝ) ≤ K^d)
    (hnf : NoFold (fun s => ‖a s‖) S (K^2)) :
    exp (-20 * (10^4*(D:ℝ)^2)) ≤ ∑ s, ‖convSq a s‖ := by
  let p : Law A := ⟨fun i => ‖a i‖,fun _ => norm_nonneg _,hsum⟩
  have hs (i) : 0 < p i → i ∈ S := fun hi => (hsup i).mpr (norm_pos_iff.mp hi)
  have hsmall : Stretched.small p K d := by
    exact le_trans (Nat.cast_le.mpr (card_le_card
      (fun i hi => hs i (mem_filter.mp hi).2))) hcard
  obtain ⟨n,l,h⟩ := TwoThirds.scale_exists hd hD hk hl
  rw [h.hL,← Fintype.card_fin n] at h
  have hσ (x : A) : (p x : ℂ)*GroupFusion.phase (a x) = a x := by
    rw [← Complex.real_smul]
    exact GroupFusion.phase_recover _
  have hb := lower h hh hsmall (stable h hs hcard hnf) (σ := fun x => GroupFusion.phase (a x))
    (fun x => GroupFusion.phase_unit _)
  simpa only [residualSum,hσ] using hb.le

end LogRank.Scalar
