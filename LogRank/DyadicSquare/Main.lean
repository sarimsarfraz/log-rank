module
public import LogRank.DyadicSquare.Loss
public import LogRank.DyadicRestrict.Square
public import LogRank.DyadicRestrict.Spectrum

/-!
# Signed dyadic squares on the generated Walsh support
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {f : G → Bool} {w : Law (freq f)} {N T r : ℕ} {B L : ℝ}

/-- Any removed set of pairs has squared error at most its mass times the fiber budget. -/
theorem SplitBound.signed_omission (hf : SplitBound (spectrum f) w N B)
    (hG : ∀ x : G, x+x = 0) (R : freq f → freq f → Prop) :
    (∑ h, ((∑ a ∈ univ.filter (fun a => ¬R a (h-a)),
        k w N a (h-a) * signed f w N a * signed f w N (h-a)) -
      (if h = 0 then 1 / Z (spectrum f) w N else 0))^2) ≤
        B * pairMass (tilt (spectrum f) w N) R :=
  hf.omission (signed_sq w N hG) R (signed_square w N hG)

theorem signed_omission (hG : ∀ x : G, x+x = 0) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B)
    (R : freq f → freq f → Prop) :
    (∑ h, ((∑ a ∈ univ.filter (fun a => ¬R a (h-a)),
        k w N a (h-a) * signed f w N a * signed f w N (h-a)) -
      (if h = 0 then 1 / Z (spectrum f) w N else 0))^2) ≤
        B * pairMass (tilt (spectrum f) w N) R :=
  (splitBound_of_full hB hf).signed_omission hG R

theorem signed_defect (hG : ∀ x : G, x+x = 0) (h : Minimum (spectrum f) w N T (1/L^10))
    (hr : 2 ≤ r) (hs : sparsity f ≤ r) (hL : 1000 ≤ L) (hl : log (2 * (r:ℝ)) ≤ L)
    (htop : (topTime N : ℝ) ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T) :
    defect (spectrum f) w N ≤ 48 / L^8 :=
  h.defect_scale hr ((card_spectrum _).trans hs) (spectrum_floor hG hs) hL hl htop hn ht

/-- A support-restricted fiber bound suffices for the unweighted short square. -/
theorem SplitBound.signed_truncation (hf : SplitBound (spectrum f) w N B)
    (hG : ∀ x : G, x+x = 0) (h : Minimum (spectrum f) w N T (1/L^10))
    (hr : 2 ≤ r) (hs : sparsity f ≤ r) (hL : 1000 ≤ L) (hl : log (2 * (r:ℝ)) ≤ L)
    (htop : (topTime N : ℝ) ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T) (hB : 0 < B) :
    (∀ h, ((shortList (spectrum f) w N h).card:ℝ) ≤ 4 * B) ∧
    pairMass (tilt (spectrum f) w N) (fun a b => 1/2 < |k w N a b - 1|) ≤ 192 / L^8 ∧
    (∑ h, ((∑ a ∈ shortList (spectrum f) w N h, signed f w N a * signed f w N (h-a)) -
      (if h = 0 then 1 / Z (spectrum f) w N else 0))^2) ≤ 192 * B / L^8 := by
  have hd := signed_defect hG h hr hs hL hl htop hn ht
  exact ⟨hf.short_card, defect_far hd, hf.truncation hB (signed_sq w N hG)
    (signed_square w N hG) hd⟩

/-- With the full fiber bound, all three conclusions hold at the same numerical scales. -/
theorem signed_truncation
    (hG : ∀ x : G, x+x = 0) (h : Minimum (spectrum f) w N T (1/L^10))
    (hr : 2 ≤ r) (hs : sparsity f ≤ r) (hL : 1000 ≤ L) (hl : log (2 * (r:ℝ)) ≤ L)
    (htop : (topTime N : ℝ) ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B) :
    (∀ h, ((shortList (spectrum f) w N h).card:ℝ) ≤ 4 * B) ∧
    pairMass (tilt (spectrum f) w N) (fun a b => 1/2 < |k w N a b - 1|) ≤ 192 / L^8 ∧
    (∑ h, ((∑ a ∈ shortList (spectrum f) w N h, signed f w N a * signed f w N (h-a)) -
      (if h = 0 then 1 / Z (spectrum f) w N else 0))^2) ≤ 192 * B / L^8 :=
  (splitBound_of_full hB hf).signed_truncation hG h hr hs hL hl htop hn ht hB

theorem signed_truncation_sum
    (hG : ∀ x : G, x+x = 0) (h : Minimum (spectrum f) w N T (1/L^10))
    (hr : 2 ≤ r) (hs : sparsity f ≤ r) (hL : 1000 ≤ L) (hl : log (2 * (r:ℝ)) ≤ L)
    (htop : (topTime N : ℝ) ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T) (hB : 0 < B)
    (hf : ∀ a b, 0 < spectrum f a → 0 < spectrum f b → ∑ x, k w N x (a+b-x)^2 ≤ B) :
    (∑ h, ((∑ a ∈ univ.filter (fun a => |k w N a (h-a) - 1| ≤ 1/2),
        signed f w N a * signed f w N (h-a)) -
      (if h = 0 then 1 / Z (spectrum f) w N else 0))^2) ≤ 192 * B / L^8 := by
  simpa only [shortList_sum (signed_sq w N hG)] using
    (signed_truncation hG h hr hs hL hl htop hn ht hB hf).2.2

end LogRank.Dyadic

#print axioms LogRank.Dyadic.weighted_masked
#print axioms LogRank.Dyadic.weighted_square
#print axioms LogRank.Dyadic.signed_omission
#print axioms LogRank.Dyadic.signed_truncation
#print axioms LogRank.Dyadic.signed_truncation_sum
