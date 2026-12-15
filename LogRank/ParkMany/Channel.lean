module
public import LogRank.ParkMany.Coordinate

/-! Information and total divergence of independent marks on a fixed-sum tuple. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Many
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton LogRank.Dyadic

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I]

def mark (t : (I → G) × (I → G)) := t.1 + t.2

def residual (μ : Law (I → G)) (Y : Law G) :=
  condH (μ.pair (Y.samples I)) mark Prod.fst

theorem push_marks (μ : Law (I → G)) (Y : Law G) :
    μ.bind Y.noisy = (μ.pair (Y.samples I)).push mark := by
  apply ext_E
  intro f
  simp only [E_bind,E_noisy,E_push,E_pair,mark,add_comm]

theorem mark_info (μ : Law (I → G)) (Y : Law G) :
    μ.E (fun a => (Y.noisy a).KL (μ.bind Y.noisy)) = μ.H - residual μ Y := by
  have hi : Function.Injective (fun t : (I → G) × (I → G) => (mark t,t.1)) := by
    intro t s he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    rw [mark,mark,h₂] at h₁
    exact Prod.ext h₂ (add_left_cancel h₁)
  have hs (a : I → G) : (Y.noisy a).H = (Y.samples I).H := by
    rw [noisy_shift]
    exact H_inj _ (fun _ _ he => add_right_cancel he)
  have hc := chain (μ.pair (Y.samples I)) mark Prod.fst
  rw [H_inj _ hi,H_pair] at hc
  rw [H_bind_gap,push_marks,residual]
  simp only [hs,E_const]
  linarith

variable {μ : Law (I → G)} {h : G} {Y : Law G}

theorem Fixed.total_noise (hm : Fixed μ h) (Y : Law G) :
    (μ.bind Y.noisy).push (fun x => ∑ i, x i) = (Y.walk (Fintype.card I)).shift h := by
  rw [bind_push]
  ext z
  rw [bind_apply,← μ.E_const (((Y.walk (Fintype.card I)).shift h) z)]
  exact μ.E_congr fun x hx => by rw [push_noisy_sum,hm x hx]

theorem Fixed.info (hm : Fixed μ h) (hY : ∀ x, 0 < Y x) :
    μ.H - residual μ Y + D (Y.walk (Fintype.card I)) h ≤
      μ.E (fun a => ∑ i, D Y (a i)) := by
  have ha : (μ.bind Y.noisy).AC (Y.samples I) :=
    fun _ _ => prod_pos fun _ _ => hY _
  have ht := KL_push_le ha (fun x => ∑ i, x i)
  rw [hm.total_noise,push_samples_sum] at ht
  have hc := KL_chain μ Y.noisy (Y.samples I)
  rw [mark_info] at hc
  simp only [KL_noisy _ hY] at hc
  unfold D
  rw [hc]
  exact add_le_add le_rfl ht

end LogRank.Park.Many
