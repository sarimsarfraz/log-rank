module
public import LogRank.TangentOptimize.Defect

/-! Passing the commutation estimate from a compressed test to the exact one. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {W : Matrix (X × U) X ℝ} {p : Signal μ S} {v : Signal μ U}
  {K D e b m T ε C : ℝ} {L : ℕ}
  (t : Estimates v p W K D e b m T ε C L)
include t


lemma raw_nn : 0 ≤ raw b m := by
  have hh := t.bound (fun _ (_ : Unit) => 1)
  have he := signal_rms (unitSignal μ)
  change rms μ (fun _ (_ : Unit) => 1) = 1 at he
  rw [he,mul_one] at hh
  exact (rms_nn _ _).trans hh

lemma defect_bound {J : X → Matrix Y V ℝ} {A : ℝ}
    (ha : 0 ≤ A) (hj : ∀ x, 0 < μ x → Op (J x) A)
    {h : X → Y → ℝ} (hh : Bdd μ h 1) :
    rms μ (defect W J h) ≤ 2 * raw b m * A := by
  have he : Bdd μ (fun x => (J x)ᵀ *ᵥ h x) A := by
    intro x hx
    simpa only [mul_one] using (hj x hx).transpose.eval (hh x hx)
  have hx := t.bound h
  have ht : rms μ (action W h) ≤ raw b m :=
    hx.trans (mul_le_of_le_one_right (raw_nn t) (rms_le zero_le_one hh))
  have h₁ := (t.bound _).trans (mul_le_mul_of_nonneg_left (rms_le ha he) (raw_nn t))
  have h₂ := (rms_move ha (fun x hx => (hj x hx).transpose) (action W h)).trans
    (mul_le_mul_of_nonneg_left ht ha)
  exact (rms_sub μ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

variable {Q : Matrix Y (Z × V) ℝ} {A : ℝ} {h : X → Y → ℝ} {a : X → Z → ℝ}

lemma frozen_bound (hq : Op Q A) (ha : Bdd μ a 1) (hh : Bdd μ h 1) :
    rms μ (defect W (frozen Q a) h) ≤ 2 * raw b m * A :=
  defect_bound t hq.nn (fun i hi => (hq.slice _).mono
    (mul_le_of_le_one_right hq.nn (ha i hi))) hh

lemma weak_frozen (hZ : (Fintype.card Z : ℝ) ≤ K^D)
    (hY : (Fintype.card Y : ℝ) ≤ K^D) (hV : (Fintype.card V : ℝ) ≤ K^D)
    (hUV : (Fintype.card (U × V) : ℝ) ≤ K^(2*D))
    (hQ : Op Q A) (ha : Bdd μ a 1) (hna : Named μ p.v a b)
    (hh : Bdd μ h 1) (hnh : Named μ p.v h b)
    {z : X → U × V → ℝ} {ζ : ℝ} (hζ : 0 ≤ ζ) (hz : Almost μ z T ζ) :
    |pair μ z (defect W (frozen Q a) h)| ≤
      error C D e b m ε * A * rms μ z + ζ * (2*raw b m*A) := by
  obtain ⟨B,hb,he⟩ := hz
  let z' x := B *ᵥ z x
  let f := defect W (frozen Q a) h
  have hc : |pair μ z' f| ≤ error C D e b m ε * A * rms μ z := by
    rw [show f = defect W (frozen Q a) h from rfl,defect_frozen]
    exact t.commute a h B z Q A hZ hY hV hUV ha hna hh hnh hb hQ
  have hd : |pair μ (z-z') f| ≤ ζ*(2*raw b m*A) :=
    pair_bound (rms_le hζ he) (frozen_bound t hQ ha hh)
  rw [pair_sub_left] at hd
  have hu := (abs_add_le _ _).trans (add_le_add hc hd)
  rwa [add_sub_cancel] at hu

end LogRank.TangentOptimize
