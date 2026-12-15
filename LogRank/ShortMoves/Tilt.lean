module
public import LogRank.ShortMoves.Spec

/-! One temperature gives a separated dominant value on a finite alphabet. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Real

variable {S : Finset ℝ} {h : ℝ}

/-- A gap at a neighboring temperature propagates by a factor exp(−h). -/
lemma propagate {p q a b u t : ℝ} (hp : 0 ≤ p)
    (hm : q * exp (u*b) ≤ p * exp (u*a))
    (he : h ≤ (t-u)*(a-b)) :
    q * exp (t*b) ≤ exp (-h) * (p * exp (t*a)) := by
  calc
    _ = q * exp (u*b) * exp ((t-u)*b) := by
      rw [mul_assoc,← exp_add]; ring_nf
    _ ≤ p * exp (u*a) * exp ((t-u)*b) := mul_le_mul_of_nonneg_right hm (exp_pos _).le
    _ = p * exp (u*a+(t-u)*b) := by rw [exp_add,mul_assoc]
    _ ≤ p * exp (-h+t*a) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hp
    _ = _ := by rw [exp_add]; ring

theorem tilt (hs : S.Nonempty)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a+1 ≤ b)
    (p : ℝ → ℝ) (hp : ∀ a, 0 ≤ p a) (hh : 0 ≤ h) :
    ∃ a ∈ S, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2*S.card*h ∧
      ∀ b ∈ S, b ≠ a → p b * exp (t*b) ≤ exp (-h) * (p a * exp (t*a)) := by
  let t (i : ℕ) := 2*(i:ℝ)*h
  choose a ha hm using fun i : ℕ => S.exists_max_image (fun b => p b * exp (t i*b)) hs
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (S.card+1)) (t := S) (by rw [card_range]; omega) (f := a) (fun i _ => ha i)
  have step (i j : ℕ) (hij : i < j) (hj : j ∈ range (S.card+1)) (he : a i = a j) :
      ∃ a ∈ S, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2*S.card*h ∧
        ∀ b ∈ S, b ≠ a → p b * exp (t*b) ≤ exp (-h) * (p a * exp (t*a)) := by
    have hj' : (j:ℝ) ≤ S.card := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj))
    have hij' : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have ht : t i + 2*h ≤ t j := by unfold t; nlinarith
    have ht' : t j ≤ 2*S.card*h := by unfold t; gcongr
    refine ⟨a i,ha i,t i+h,by unfold t; positivity,by linarith,?_⟩
    intro b hb hne
    rcases lt_or_gt_of_ne hne with hl|hr
    · exact propagate (hp _) (hm i b hb)
        (by nlinarith [hsep _ hb _ (ha i) hl])
    have hg := hm j b hb
    rw [← he] at hg
    have hd : 1 ≤ b - a i := by linarith [hsep _ (ha i) _ hb hr]
    apply propagate (hp _) hg
    nlinarith [mul_le_mul (show h ≤ t j - (t i+h) by linarith) hd
      (by norm_num) (by linarith)]
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact step i j h' hj he
  exact step j i h' hi he.symm

variable {U : Type}

lemma group_value (M : U → ℝ) (A : Finset U) (t b : ℝ) :
    (∑ z ∈ A with M z = b, exp (t*M z)) = ((A.filter fun z => M z = b).card:ℝ)*exp (t*b) := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

theorem concentrate (M : U → ℝ) (A : Finset U) (ha : A.Nonempty)
    (hs : ∀ z ∈ A, M z ∈ S) (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a+1 ≤ b)
    (hh : 0 ≤ h) :
    ∃ a ∈ S, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2*S.card*h ∧
      (∑ z ∈ A with M z ≠ a, exp (t*M z)) ≤
      (S.card:ℝ)*exp (-h) * ∑ z ∈ A, exp (t*M z) := by
  let p (x : ℝ) : ℝ := (A.filter fun z => M z = x).card
  obtain ⟨a,ha',t,ht,ht',hm⟩ := tilt (S := S)
    ⟨_,hs _ ha.choose_spec⟩ hsep p (fun _ => Nat.cast_nonneg _) hh
  refine ⟨a,ha',t,ht,ht',?_⟩
  let B := A.filter fun z => M z ≠ a
  have hv : ∀ z ∈ B, M z ∈ S := fun z hz => hs _ (mem_filter.mp hz).1
  have hmax : p a*exp (t*a) ≤ ∑ z ∈ A, exp (t*M z) := by
    unfold p
    rw [← group_value]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)
  rw [← sum_fiberwise_of_maps_to hv, mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  by_cases hba : b = a
  · have he : B.filter (fun z => M z = b) = ∅ := by
      ext z
      simp [B,hba]
    rw [he,sum_empty]
    exact mul_nonneg (exp_pos _).le (sum_nonneg fun _ _ => (exp_pos _).le)
  have hsub : B.filter (fun z => M z = b) ⊆ A.filter (fun z => M z = b) :=
    filter_subset_filter _ (filter_subset _ _)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (exp_pos _).le)).trans ?_
  rw [group_value]
  exact (hm _ hb hba).trans (mul_le_mul_of_nonneg_left hmax (exp_pos _).le)

end LogRank.ShortMoves
