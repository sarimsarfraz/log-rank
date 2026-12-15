module
public import LogRank.Stretched.Tail
public import LogRank.Heat.Rows

/-!
# Lists indexed by possible parent sets

Each entry is a function of the indicated input positions alone. Entries
are defined even for tuples of mass zero. This will let us vary a position
along its entire coordinate line when choosing projections.
-/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq I] {L K : ℝ} {D d : ℕ}

def sets (I : Type) [Fintype I] (D : ℕ) : Finset (Finset I) :=
  univ.filter fun s => s.card ≤ D

omit [DecidableEq I] in
@[simp] theorem mem_sets (s : Finset I) : s ∈ sets I D ↔ s.card ≤ D := by simp [sets]

theorem sets_card (h : Scale d D (Fintype.card I) K L) :
    ((sets I D).card : ℝ) ≤ exp (L/80) := by
  let n := Fintype.card I
  have hn : 1 ≤ n := le_trans (by decide) h.n_two
  have h1 : sets I D ⊆ (range (D+1)).biUnion (fun k => powersetCard k (univ : Finset I)) := by
    intro s hs
    exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (Nat.lt_succ_of_le ((mem_sets s).mp hs)),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have h2 : (sets I D).card ≤ (D+1) * n^D := by
    refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
    rw [← card_range (D+1), ← smul_eq_mul, ← sum_const]
    simp only [card_range,card_powersetCard,card_univ]
    exact sum_le_sum fun i hi => (Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hi)))
  have h3 : (n:ℝ) ^ D ≤ exp ((D:ℝ) * (110 * (D:ℝ)^2)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h.hn _
  calc
    _ ≤ ((D:ℝ)+1) * (n:ℝ)^D := by exact_mod_cast h2
    _ ≤ ((D:ℝ)+1) * exp ((D:ℝ) * (110 * (D:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ _ := absorb_exp (by linarith only [h.D1,h.D2,h.D3,h.hL])

structure Catalog (η : Law G) (I : Type) [Fintype I] [DecidableEq I] (L : ℝ) where
  entry : Finset I → (I → G) → Finset G
  depends : ∀ s x y, (∀ i ∈ s, x i = y i) → entry s x = entry s y
  card : ∀ s x, ((entry s x).card : ℝ) ≤ exp L
  positive : ∀ s x a, a ∈ entry s x → 0 < η a
  chance : ∀ s a, (η.samples I).prob (fun x => a ∈ entry s x) ≤ exp L * η a
  empty : ∀ x, entry ∅ x = ∅

namespace Catalog

variable {η : Law G} (C : Catalog η I L)

def other (D : ℕ) (i : I) (x : I → G) : Finset G :=
  ((sets I D).filter fun s => i ∉ s).biUnion (fun s => C.entry s x)

theorem mem_other {s : Finset I} {i : I} {x : I → G} {a : G}
    (hs : s.card ≤ D) (hi : i ∉ s) (ha : a ∈ C.entry s x) : a ∈ C.other D i x :=
  mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨(mem_sets _).mpr hs,hi⟩,ha⟩

theorem other_pos {i : I} {x : I → G} {a : G} (ha : a ∈ C.other D i x) : 0 < η a := by
  obtain ⟨s,_,hs⟩ := mem_biUnion.mp ha
  exact C.positive s x a hs

theorem other_eq (D : ℕ) (i : I) {x y : I → G} (h : ∀ j, j ≠ i → x j = y j) :
    C.other D i x = C.other D i y := by
  apply biUnion_congr rfl
  intro s hs
  exact C.depends s x y fun j hj => h _ (fun he => (mem_filter.mp hs).2 (he ▸ hj))

theorem other_card (h : Scale d D (Fintype.card I) K L) (i : I) (x : I → G) :
    ((C.other D i x).card : ℝ) ≤ exp (2*L) := by
  let S := (sets I D).filter fun s => i ∉ s
  have hs : (S.card : ℝ) ≤ exp (L/80) :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (sets_card h)
  calc
    _ ≤ ∑ s ∈ S, ((C.entry s x).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := S) (t := fun s => C.entry s x))
    _ ≤ ∑ _s ∈ S, exp L := sum_le_sum fun _ _ => C.card _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right hs (exp_pos _).le)
      rw [← exp_add,exp_le_exp]
      linarith only [h.L1]

variable [AddCommGroup G]

def V (D : ℕ) (i : I) (x : I → G) : AddSubgroup G :=
  AddSubgroup.closure (C.other D i x : Set G)

def separates (D : ℕ) (x : I → G) : Prop :=
  ∀ s : Finset I, s.card ≤ D → ∀ a ∈ C.entry s x, ∀ b ∈ C.entry s x,
    (∀ i ∈ s, a - b ∈ C.V D i x) → a = b

def admissible (D : ℕ) (K : ℝ) (x : I → G) (a : G) : Prop :=
  (Rows.J η K x a).card ≤ D ∧ a ∈ C.entry (Rows.J η K x a) x

end Catalog
end LogRank.Stretched
