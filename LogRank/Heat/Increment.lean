module
public import LogRank.Heat.Pinsker
public import LogRank.Entropy.Walk

/-!
# Two-label information as an entropy increment

Conditioning an independent pair on the final sum yields the exact
second difference of the walk entropy. The formulas use only finite
probability and remain valid with zeros in the reference law.
-/

@[expose] public section
noncomputable section
namespace LogRank.Heat.Rows
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] (η : Law G)

theorem E_b_total (m : ℕ) (f : G → G → G → ℝ) :
    (η.walk (m+2)).E (fun q => ∑ a, ∑ c, b η (m+2) q a c * f q a c) =
      η.E (fun a => η.E fun c => (η.walk m).E fun u => f (a+(c+u)) a c) := by
  let I := Fin (m+2)
  let i : I := 0
  let j : I := 1
  have hij : i ≠ j := by simp [i,j]
  let s (x : I → G) := ∑ k, x k
  have h := E_b η hij (fun x => f (s x))
  rw [Fintype.card_fin,E_samples_sum_fin η (m+2) (fun q =>
    ∑ a, ∑ c, b η (m+2) q a c * f q a c)] at h
  rw [← h]
  calc
    _ = (draw η I).E (fun t => f (s t.2) (t.2 i) (t.2 j)) :=
      (draw η I).E_congr fun t ht => by rw [show s t.1 = s t.2 from (coupling η I).same t ht]
    _ = _ := by
      rw [E_right η (fun y => f (s y) (y i) (y j))]
      simpa only [show Fintype.card I = m+2 from Fintype.card_fin _,Nat.add_sub_cancel,s] using
        E_two_sum η hij (fun a c q => f q a c)

theorem pair_log (m : ℕ) {a c u : G} (ha : 0 < η a) (hc : 0 < η c)
    (hu : 0 < η.walk m u) :
    log (b η (m+2) (a+(c+u)) a c) -
      log (p η (m+2) (a+(c+u)) a * p η (m+2) (a+(c+u)) c) =
    log (η.walk m u) + log (η.walk (m+2) (a+(c+u))) -
      log (η.walk (m+1) (c+u)) - log (η.walk (m+1) (a+u)) := by
  have hcu : 0 < η.walk (m+1) (c+u) := by rw [walk_succ]; exact η.conv_pos _ hc hu
  have hau : 0 < η.walk (m+1) (a+u) := by rw [walk_succ]; exact η.conv_pos _ ha hu
  have hq : 0 < η.walk (m+2) (a+(c+u)) := by rw [walk_succ]; exact η.conv_pos _ ha hcu
  simp only [b,p,Nat.add_sub_cancel,show m+2-1 = m+1 by omega,add_sub_cancel_left,
    show a + (c + u) - c = a + u by abel]
  rw [log_div (mul_pos (mul_pos ha hc) hu).ne' hq.ne',
    log_mul (mul_pos ha hc).ne' hu.ne',log_mul ha.ne' hc.ne',
    log_mul (div_pos (mul_pos ha hcu) hq).ne' (div_pos (mul_pos hc hau) hq).ne',
    log_div (mul_pos ha hcu).ne' hq.ne',log_div (mul_pos hc hau).ne' hq.ne',
    log_mul ha.ne' hcu.ne',log_mul hc.ne' hau.ne']
  ring

theorem E_pairInfo (m : ℕ) :
    (η.walk (m+2)).E (pairInfo η (m+2)) = η.loss (m+1) - η.loss m := by
  let L (n : ℕ) x := log (η.walk n x)
  have h1 : (η.E fun a => (η.walk m).E fun u => L (m+1) (a+u)) =
      -(η.walk (m+1)).H := by
    rw [← E_conv η _ (L (m+1)),← walk_succ,H,neg_neg]
  have h2 : (η.E fun a => η.E fun c => (η.walk m).E fun u => L (m+2) (a+(c+u))) =
      -(η.walk (m+2)).H := by
    have hz (a : G) := η.E_conv (η.walk m) (fun v => L (m+2) (a+v))
    simp_rw [← hz,← walk_succ]
    rw [← E_conv η _ (L (m+2)),← walk_succ,H,neg_neg]
  unfold pairInfo
  rw [E_b_total η m (fun q a c => log (b η (m+2) q a c) -
    log (p η (m+2) q a * p η (m+2) q c))]
  calc
    _ = η.E (fun a => η.E fun c => (η.walk m).E fun u =>
      L m u + L (m+2) (a+(c+u)) - L (m+1) (c+u) - L (m+1) (a+u)) := by
      exact η.E_congr fun _ ha => η.E_congr fun _ hc =>
        (η.walk m).E_congr fun _ hu => pair_log η m ha hc hu
    _ = _ := by
      have h0 : (η.walk m).E (L m) = -(η.walk m).H := by rw [H,neg_neg]
      simp only [E_sub,E_add,E_const,h0,h1,h2,loss,gain]
      ring

theorem mean_gap_sq (m : ℕ) :
    ((η.walk (m+2)).E (gap η (m+2)))^2 ≤ 4 * (η.loss (m+1) - η.loss m) := by
  rw [← E_pairInfo,← E_mul_left]
  exact ((η.walk _).sq_E_le _).trans
    ((η.walk _).E_mono fun _ h => gap_sq η (by omega) h)

end LogRank.Heat.Rows
