module
public import LogRank.MonoidRows.Mass
public import LogRank.Heat.Pinsker

/-! Exact one- and two-coordinate disintegrations on a finite additive monoid. -/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommMonoid G] (η : Law G)

/-- Conditional divergence of two labels from independent copies given their sum. -/
def pairInfo (n : ℕ) (q : G) : ℝ :=
  ∑ a, ∑ c, b η n q a c * (log (b η n q a c) - log (p η n q a * p η n q c))

theorem gap_sq {n : ℕ} (hn : 2 ≤ n) {q : G} (hq : 0 < MonoidHeat.walk η n q) :
    gap η n q ^ 2 ≤ 4 * pairInfo η n q := by
  let μ : G × G → ℝ := fun x => b η n q x.1 x.2
  let ν : G × G → ℝ := fun x => p η n q x.1 * p η n q x.2
  have hm : ∑ x, μ x = 1 := by rw [Fintype.sum_prod_type]; exact b_total η hn hq
  have hv : ∑ x, ν x = 1 := by
    simp only [Fintype.sum_prod_type,ν,← mul_sum,p_total η (show 1 ≤ n by omega) hq,mul_one]
  have hs := pinsker μ ν (fun _ => b_nn η _ _ _ _)
    (fun _ => mul_nonneg (p_nn η _ _ _) (p_nn η _ _ _)) hm hv (fun _ => b_ac η hn)
  simpa only [Fintype.sum_prod_type,μ,ν,pairInfo,gap] using hs


theorem E_p_total (m : ℕ) (f : G → G → ℝ) :
    (MonoidHeat.walk η (m+1)).E (fun q => ∑ a, p η (m+1) q a * f q a) =
      η.E (fun a => (MonoidHeat.walk η m).E fun u => f (a+u) a) := by
  let I := Fin (m+1)
  let i : I := 0
  let s (x : I → G) := ∑ k, x k
  have h := E_p η i (fun x => f (s x))
  rw [Fintype.card_fin,MonoidHeat.E_samples_sum_fin η (m+1) (fun q =>
    ∑ a, p η (m+1) q a * f q a)] at h
  rw [← h]
  calc
    _ = (draw η I).E (fun t => f (s t.2) (t.2 i)) :=
      (draw η I).E_congr fun t ht => by rw [show s t.1 = s t.2 from (coupling η I).same t ht]
    _ = _ := by
      rw [E_right η (fun y => f (s y) (y i))]
      simpa only [show Fintype.card I = m+1 from Fintype.card_fin _,Nat.add_sub_cancel,s] using
        E_one_sum η i (fun a q => f q a)

theorem E_b_total (m : ℕ) (f : G → G → G → ℝ) :
    (MonoidHeat.walk η (m+2)).E (fun q => ∑ a, ∑ c, b η (m+2) q a c * f q a c) =
      η.E (fun a => η.E fun c => (MonoidHeat.walk η m).E fun u => f (a+(c+u)) a c) := by
  let I := Fin (m+2)
  let i : I := 0
  let j : I := 1
  have hij : i ≠ j := by simp [i,j]
  let s (x : I → G) := ∑ k, x k
  have h := E_b η hij (fun x => f (s x))
  rw [Fintype.card_fin,MonoidHeat.E_samples_sum_fin η (m+2) (fun q =>
    ∑ a, ∑ c, b η (m+2) q a c * f q a c)] at h
  rw [← h]
  calc
    _ = (draw η I).E (fun t => f (s t.2) (t.2 i) (t.2 j)) :=
      (draw η I).E_congr fun t ht => by rw [show s t.1 = s t.2 from (coupling η I).same t ht]
    _ = _ := by
      rw [E_right η (fun y => f (s y) (y i) (y j))]
      simpa only [show Fintype.card I = m+2 from Fintype.card_fin _,Nat.add_sub_cancel,s] using
        E_two_sum η hij (fun a c q => f q a c)

theorem E_b_remove (m : ℕ) (f : G → G → G → ℝ) :
    (MonoidHeat.walk η (m+2)).E (fun q => ∑ a, ∑ c, b η (m+2) q a c * f q a c) =
      η.E (fun a => (MonoidHeat.walk η (m+1)).E fun v =>
        ∑ c, p η (m+1) v c * f (a+v) a c) := by
  rw [E_b_total]
  exact η.E_congr fun a _ => (E_p_total η m (fun v c => f (a+v) a c)).symm

theorem p_pos {m : ℕ} {a v : G} (ha : 0 < η a) (hv : 0 < MonoidHeat.walk η m v) :
    0 < p η (m+1) (a+v) a := by
  rw [p,Nat.add_sub_cancel]
  exact div_pos (mul_pos ha (hv.trans_le
    ((MonoidHeat.walk η m).prob_ge (fun t => a+t=a+v) rfl))) (walk_pos η ha hv)

theorem b_pos {m : ℕ} {a v c : G} (ha : 0 < η a)
    (hv : 0 < MonoidHeat.walk η (m+1) v) (hc : 0 < p η (m+1) v c) :
    0 < b η (m+2) (a+v) a c := by
  rw [p,Nat.add_sub_cancel] at hc
  have hh := (div_pos_iff_of_pos_right hv).mp hc
  rw [b,Nat.add_sub_cancel,mul_assoc]
  refine div_pos (mul_pos ha (hh.trans_le ?_)) (walk_pos η ha hv)
  refine mul_le_mul_of_nonneg_left ?_ (η.nn _)
  exact prob_mono _ fun t ht => congrArg (a + ·) ht

end LogRank.MonoidRows
