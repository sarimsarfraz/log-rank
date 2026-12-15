module
public import LogRank.TangentCoarse.Trim

/-!
# Simultaneous regularization for the search
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V P : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype P]
    {μ ν : Law X} {K D σ a b : ℝ} {Q L j m : ℕ}

def regSize (D Q σ : ℝ) : ℝ :=
  2 + log (2+(Q+2)) + log (2*((Q+1)*D)) + 1/σ

def restrictSignal (u : Signal μ V) (hν : ν.AC μ) : Signal ν V :=
  ⟨u.v,fun x hx => u.unit _ (hν x hx)⟩

lemma power_dim (hk : 2 ≤ K) (hd : 0 ≤ D) (hV : (Fintype.card V:ℝ) ≤ K^D)
    (hj : j ≤ Q) :
    (Fintype.card (Fin j → V):ℝ) ≤ K^(((Q:ℝ)+1)*D) := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hV j).trans ?_
  rw [← rpow_mul_natCast (by linarith : 0 ≤ K),mul_comm]
  exact rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one)) hd)

lemma reg_one (h : Regularization L) (hk : 2 ≤ K) (hd : 1 ≤ D)
    (ha : 0 < a) (hb : a < b) (hb' : b ≤ 1) (hσ : b-a = σ)
    (hr : (2 + log 3 + log (2*D) + 1/σ)^L ≤ log K)
    (hV : (Fintype.card V:ℝ) ≤ K^D) {v : X → V → ℝ} (hv : Bdd μ v 1) :
    ∃ ν, Shift μ ν (K^b) ∧ Scalar ν K a v := by
  obtain ⟨ν,hν,hc,_,_⟩ := h (V := fun _ : Unit => V) hk hd ha hb hb'
    (by simpa [hσ,show (2:ℝ)+1 = 3 by norm_num] using hr) (fun _ => hV) μ (fun _ => v) (fun _ => hv.mono (by norm_num))
  exact ⟨ν,hν,hc ()⟩


lemma reg_powers (h : Regularization L) (hk : 2 ≤ K) (hd : 1 ≤ D)
    (ha : 0 < a) (hb : a < b) (hb' : b ≤ 1) (hσ : b-a = σ)
    (hr : regSize D Q σ ^ L ≤ log K)
    (hV : (Fintype.card V:ℝ) ≤ K^D) (v : Signal μ V) :
    ∃ ν, Shift μ ν (K^b) ∧ Scalar ν K a v.v ∧ Powers ν K a Q v.v := by
  let J := Option (Fin (Q+1))
  let R : J → Type := Option.rec (motive := fun _ => Type) V (fun i => Fin i.val → V)
  let ι : ∀ j, Fintype (R j) := Option.rec (motive := fun j => Fintype (R j))
    (inferInstanceAs (Fintype V)) (fun i => inferInstanceAs (Fintype (Fin i.val → V)))
  let f : ∀ j, @Signal X _ μ (R j) (ι j) :=
    @Option.rec _ (fun j => @Signal X _ μ (R j) (ι j)) v (fun i => v.copies i.val)
  have hd' : 1 ≤ ((Q:ℝ)+1)*D := one_le_mul_of_one_le_of_one_le (by simp) hd
  have hR : ∀ j, (@Fintype.card (R j) (ι j):ℝ) ≤ K^(((Q:ℝ)+1)*D) := by
    rintro (_|i)
    · exact hV.trans (rpow_le_rpow_of_exponent_le (by linarith)
        (le_mul_of_one_le_left (by linarith) (by simp)))
    exact power_dim hk (by linarith) hV (Nat.le_of_lt_succ i.isLt)
  have hr' : (2 + log (2+(Fintype.card J:ℝ)) + log (2*(((Q:ℝ)+1)*D)) + 1/(b-a))^L ≤
      log K := by
    simpa only [J,Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
      show (Q:ℝ)+1+1 = Q+2 by ring,hσ,regSize] using hr
  obtain ⟨ν,hν,hc,_,_⟩ := @h X J _ _ R ι K _ a b hk hd' ha hb hb' hr' hR μ
    (fun j => @Signal.v X _ μ (R j) (ι j) (f j)) (by
      rintro (_|i)
      · exact (signal_bdd v).mono (by norm_num)
      exact (signal_bdd (v.copies i.val)).mono (by norm_num))
  exact ⟨ν,hν,hc none,fun j _ hj => hc (some ⟨j,Nat.lt_succ_of_le hj⟩)⟩

end LogRank.TangentCoarse

