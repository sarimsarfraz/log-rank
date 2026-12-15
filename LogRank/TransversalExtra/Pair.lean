module

public import LogRank.TransversalExtra.Slice

/-!
# Pairing an even layer with its odd successor
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

open Energy Triple Adjacent

def need (d m : ℕ) : ℤ := 4 * ((3^(d-m) * d.choose m : ℕ) : ℤ)

def pairNeed (d m : ℕ) : ℤ :=
  (need d m + need d (m+1)) / (((d-m:ℕ):ℤ)+1)

variable [Fintype I] {a : I → Fin 3 → X} {b : Finset X → ℤ} {m : ℕ}
  (h : Pattern a b 2) (ha : Function.Injective (Function.uncurry a))
  (hb : BitPolynomial (ground a) b (Fintype.card I))

include h ha hb

lemma Pattern.even_layers (hm : m < Fintype.card I) (hl : 1 < m) :
    let d := Fintype.card I
    let B := bill (ground a) (scaled (ground a) b d) d
    need d m ≤ B m + (((d-m:ℕ):ℤ)+1) * B (m-1) := by
  intro d B
  let S := ground a
  let A := scaled S b d
  let Z U := (A U)^2
  have he : ∀ U, 2 ∣ A U := h.even (by decide) hb
  calc
    _ = ∑ _ ∈ faces a m, (4:ℤ) := by
      rw [sum_const,nsmul_eq_mul,faces_card ha hm.le,mul_comm]
      rfl
    _ ≤ ∑ V ∈ faces a m, (up S Z 0 V + up S Z 1 V) :=
      sum_le_sum fun _ hv => first_charge he (h.first ha hb (face_in_core hv hm hl))
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply (add_le_add (billed a A hm (by omega : 0 < m)) (billed a A hm hl)).trans
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,
        Nat.choose_one_right,Nat.cast_add]
      exact le_rfl

lemma Pattern.odd_layers (hm : m+1 < Fintype.card I) (hl : 1 < m) (hp : Even m) :
    let d := Fintype.card I
    let B := bill (ground a) (scaled (ground a) b d) d
    need d (m+1) ≤ ((d-m:ℕ):ℤ) * B m := by
  intro d B
  let S := ground a
  let A := scaled S b d
  let Z U := (A U)^2
  have he : ∀ U, 2 ∣ A U := h.even (by decide) hb
  calc
    _ = ∑ _ ∈ faces a (m+1), (4:ℤ) := by
      rw [sum_const,nsmul_eq_mul,faces_card ha hm.le,mul_comm]
      rfl
    _ ≤ ∑ V ∈ faces a (m+1), up S Z 1 V := by
      refine sum_le_sum fun V hv => ?_
      rcases zero_or_four he S V 1 with hz|hz
      swap
      · exact hz
      have hc := h.first ha hb (face_in_core hv hm (by omega))
      have hd : Fintype.card I - V.card = m+1 := by have := (mem_filter.mp hv).2; omega
      change 4 ∣ (1-((Fintype.card I - V.card : ℕ):ℤ)) * up S A 0 V + up S A 1 V - 2 at hc
      rw [hd,hz,add_zero,Nat.cast_succ] at hc
      have h₀ : (2:ℤ) ∣ up S A 0 V := dvd_sum fun U _ => he U
      have h₁ : (2:ℤ) ∣ (1 - ((m:ℤ)+1)) := by rcases hp with ⟨k,hk⟩; omega
      have h₂ : (4:ℤ) ∣ (1 - ((m:ℤ)+1)) * up S A 0 V := mul_dvd_mul h₁ h₀
      omega
    _ ≤ _ := by
      apply (billed a A hm (by omega : 1 < m+1)).trans
      rw [Nat.choose_one_right,show Fintype.card I - (m+1) + 1 = Fintype.card I - m by omega,
        Nat.add_sub_cancel]

theorem Pattern.pair_charge (hm : m+1 < Fintype.card I) (hl : 1 < m) (hp : Even m) :
    let d := Fintype.card I
    let B := bill (ground a) (scaled (ground a) b d) d
    pairNeed d m ≤ B (m-1) + B m := by
  intro d B
  have hh := add_le_add (h.even_layers ha hb (by omega : m < Fintype.card I) hl)
    (h.odd_layers ha hb hm hl hp)
  apply Int.ediv_le_of_le_mul (by positivity)
  exact hh.trans_eq (by dsimp only [B,d]; ring)

end LogRank.Transversal
