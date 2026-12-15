module

public import LogRank.MultiplicativeWalk.Space

/-!
# Continuing a private path after its first nonconstant generator
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

def twist (q g : X → Bool) (x : X) := if q x then g x else !g x

lemma sign_twist (q g : X → Bool) (x : X) : sign (twist q g x) = sign (g x) * sign (q x) := by
  cases hq : q x <;> cases hg : g x <;> norm_num [sign,twist,hq,hg]

lemma sign_ne (b : Bool) : sign b ≠ 0 := by cases b <;> norm_num [sign]

lemma sign_cancel (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

lemma sign_inj : Function.Injective sign := by
  intro a b he
  cases a <;> cases b <;> norm_num [sign] at *

variable {χ : I → X → Bool} {S A : Finset X} {V : Submodule ℝ (X → ℝ)}
  {h l m : ℕ} {i : ℕ → I} {s : ℕ → X → ℝ} {g : X → Bool}

/-- Bob's private path can start at a later time. Steps prior to l are
no longer available among the omissions. -/
def Segment (χ : I → X → Bool) (S : Finset X) (V : Submodule ℝ (X → ℝ))
    (h : ℕ) (i : ℕ → I) (s : ℕ → X → ℝ) (l m : ℕ) : Prop :=
  ∀ j, l ≤ j → j ≤ m → ∀ A ⊆ Ico l j, A.card < h →
    Fits S V (fun x => s j x * ∏ t ∈ A, sign (χ (i t) x))

/-- Witnesses are needed only on the surviving rows. A nonzero scalar
relates the initial path position to the current answer column. -/
def Route (χ : I → X → Bool) (S : Finset X) (V : Submodule ℝ (X → ℝ)) (h : ℕ)
    (g : X → Bool) : Prop :=
  Fits S V (fun x => sign (g x)) ∧
  ∃ (l m : ℕ) (i : ℕ → I) (s : ℕ → X → ℝ) (z : ℝ) (b : Bool), l ≤ m ∧ z ≠ 0 ∧
    (∀ x ∈ S, s l x = z * sign (g x)) ∧ (∀ x ∈ S, s m x = sign b) ∧
    (∀ j, l ≤ j → j < m → ∀ x ∈ S, s (j+1) x = s j x * sign (χ (i j) x)) ∧
    Segment χ S V h i s l m

theorem Paths.route [Fintype X] {f : X → Y → Bool} (hp : Paths χ f V h) (hh : 1 ≤ h)
    (y : Y) : Route χ univ V h (fun x => f x y) := by
  obtain ⟨m,i,s,b,h₀,hm,hs,he⟩ := hp y
  have hz := he 0 (Nat.zero_le _) ∅ (empty_subset _) hh
  simp only [prod_empty,mul_one] at hz
  refine ⟨⟨_,hz,fun x _ => h₀ x⟩,0,m,i,s,1,b,Nat.zero_le _,one_ne_zero,
    fun x _ => by rw [h₀,one_mul],fun x _ => hm x,fun j _ hj x _ => hs j hj x,?_⟩
  intro j _ hj B hb hc
  exact ⟨_,he j hj B (fun _ h' => mem_range.mpr (mem_Ico.mp (hb h')).2) hc,fun _ _ => rfl⟩

lemma Route.restrict (hp : Route χ S V h g) (ha : A ⊆ S) : Route χ A V h g := by
  obtain ⟨hv,l,m,i,s,z,b,hl,hz,he,hm,hs,hp⟩ := hp
  exact ⟨hv.restrict ha,l,m,i,s,z,b,hl,hz,fun x hx => he x (ha hx),fun x hx => hm x (ha hx),
    fun j hj hu x hx => hs j hj hu x (ha hx),fun j hj hu B hB hc =>
      (hp j hj hu B hB hc).restrict ha⟩

lemma Route.project (hp : Route χ S V h g) (ha : A ⊆ S) : Route χ A (cut V A) h g := by
  obtain ⟨hv,l,m,i,s,z,b,hl,hz,he,hm,hs,hp⟩ := hp
  exact ⟨hv.project ha,l,m,i,s,z,b,hl,hz,fun x hx => he x (ha hx),fun x hx => hm x (ha hx),
    fun j hj hu x hx => hs j hj hu x (ha hx),fun j hj hu B hB hc =>
      (hp j hj hu B hB hc).project ha⟩

lemma Segment.at_time (hp : Segment χ S V (h+1) i s l m) (j : ℕ) (hj : l ≤ j) (hu : j ≤ m) :
    Fits S V (s j) := by
  simpa using hp j hj hu ∅ (empty_subset _) (Nat.zero_lt_succ h)

lemma Segment.skip (hp : Segment χ S V h i s l m) : Segment χ S V h i s (l+1) m := by
  intro j hj hu B hB hc
  exact hp j (by omega) hu B (hB.trans (Ico_subset_Ico (Nat.le_succ _) le_rfl)) hc

lemma Segment.record (hp : Segment χ S V (h+1) i s l m) :
    Segment χ S (splitSpace V S (χ (i l))) h i s (l+1) m := by
  intro j hj hu B hB hc
  refine (hp.skip j hj hu B hB (by omega)).split ?_
  have hn : l ∉ B := fun hl => (Nat.lt_irrefl l) (mem_Ico.mp (hB hl)).1
  have h' := hp j (by omega) hu (insert l B)
    (insert_subset (mem_Ico.mpr ⟨le_refl _,hj⟩) (hB.trans (Ico_subset_Ico (Nat.le_succ _) le_rfl)))
    (by rw [card_insert_of_notMem hn]; omega)
  refine h'.congr fun x _ => ?_
  rw [prod_insert hn]
  ring

lemma first_step {l : ℕ} {z : ℝ} {b : Bool}
    (hl : l ≤ m) (hz : z ≠ 0)
    (he : ∀ x ∈ S, s l x = z * sign (g x)) (hm : ∀ x ∈ S, s m x = sign b)
    (hs : ∀ j, l ≤ j → j < m → ∀ x ∈ S, s (j+1) x = s j x * sign (χ (i j) x))
    (hp : Segment χ S V (h+1) i s l m) :
    Flat S g ∨ ∃ a : I, ¬ Flat S (χ a) ∧ Route χ S (splitSpace V S (χ a)) h (twist (χ a) g) := by
  by_cases hh : l = m
  · subst l
    apply Or.inl
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx⟩ := hn
      refine ⟨g x,fun y hy => sign_inj (mul_left_cancel₀ hz ?_)⟩
      rw [← he y hy,← he x hx,hm y hy,hm x hx]
    exact ⟨false,fun x hx => (hn ⟨x,hx⟩).elim⟩
  have hlt : l < m := by omega
  by_cases hf : Flat S (χ (i l))
  · obtain ⟨e,he'⟩ := hf
    exact first_step (l := l+1) hlt (mul_ne_zero hz (sign_ne e))
      (fun x hx => by rw [hs _ le_rfl hlt x hx,he x hx,he' x hx]; ring) hm
      (fun j hj => hs j (by omega)) hp.skip
  have he' (x : X) (hx : x ∈ S) : s (l+1) x = z * sign (twist (χ (i l)) g x) := by
    rw [hs _ le_rfl hlt x hx,he x hx,sign_twist,mul_assoc]
  refine Or.inr ⟨i l,hf,?_,l+1,m,i,s,z,b,hlt,hz,he',hm,fun j hj => hs j (by omega),hp.record⟩
  have ht : Fits S (splitSpace V S (χ (i l))) (s (l+1)) := by
    refine (hp.at_time _ (Nat.le_succ _) hlt).split ((hp.at_time _ le_rfl hl).congr ?_)
    intro x hx
    rw [hs _ le_rfl hlt x hx,mul_assoc,sign_cancel,mul_one]
  exact (ht.smul z⁻¹).congr fun x hx => by rw [he' x hx,inv_mul_cancel_left₀ hz]
termination_by m - l
decreasing_by omega

theorem Route.step (hp : Route χ S V (h+1) g) :
    Flat S g ∨ ∃ a : I, ¬ Flat S (χ a) ∧ Route χ S (splitSpace V S (χ a)) h (twist (χ a) g) := by
  obtain ⟨_,_,_,_,_,_,_,hl,hz,he,hm,hs,hp⟩ := hp
  exact first_step hl hz he hm hs hp

#print axioms Route.step

end LogRank.MultiplicativeWalk
