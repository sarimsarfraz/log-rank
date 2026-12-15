module
public import LogRank.MixedAnd.PrivateDegree.Certificate

/-!
# Branching on baseline answers

Keep a separate mistake budget for each possible true answer.
Computing a baseline bit and querying its certificate uses one unit
of the budget for the opposite answer. A depleted budget rules that
answer out, even when no explicit certificate of agreement was seen.
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset Fractional
open scoped Classical

variable {I X Y : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  {F : (∀ i, T i) → X → Y → Bool} {a : X → Y → ∀ i, T i} {U : Finset X} {V : Finset Y}
  {J R : Finset I} {z : ∀ i, T i} {b c u C n : ℕ}

lemma query {f : X → Y → Bool} (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (h : ∀ x ∈ U, ∀ y ∈ V, change z (a x y) ⊆ R)
    (hc : ∀ u ⊆ U, ∀ v ⊆ V, ∀ z', (∀ x ∈ u, ∀ y ∈ v, change z' (a x y) ⊆ R \ J) →
      On f u v n) :
    On f U V (n + J.card*c) := by
  induction J using Finset.induction_on generalizing U V R z with
  | empty => simpa using hc _ Subset.rfl _ Subset.rfl z (by simpa)
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi,Nat.succ_mul,← Nat.add_assoc]
    have hp : Reveals (fun x y v => a x y i = v) U V c := ⟨_,ha i,fun _ _ _ _ => rfl⟩
    refine hp.follow fun u hu v hv t ht => ?_
    refine ih (z := Function.update z i t) (R := R.erase i) ?_ ?_
    · intro x hx y hy j hj
      by_cases he : j = i
      · subst j
        simp [ht x hx y hy] at hj
      exact mem_erase.mpr ⟨he,h _ (hu hx) _ (hv hy) (by simpa [he] using hj)⟩
    intro u' hu' v' hv' z' he
    refine hc u' (hu'.trans hu) v' (hv'.trans hv) z' fun x hx y hy j hj => ?_
    obtain ⟨hj,hn⟩ := mem_sdiff.mp (he x hx y hy hj)
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact mem_sdiff.mpr ⟨hj,fun he => (mem_insert.mp he).elim hne hn⟩

def charge (p : Bool → ℕ) (s t : Bool) := if t = s then p t else p t - 1

lemma charge_sum (p : Bool → ℕ) (s : Bool) (hf : 0 < p false) (ht : 0 < p true) :
    charge p s false + charge p s true + 1 = p false + p true := by
  cases s <;> simp [charge] <;> omega

def Held (F : (∀ i, T i) → X → Y → Bool) (a : X → Y → ∀ i, T i) (U : Finset X)
    (V : Finset Y) (R : Finset I) (z : ∀ i, T i) (p : Bool → ℕ) :=
  ∀ x ∈ U, ∀ y ∈ V, change z (a x y) ⊆ R ∧
    Budget (fun t => F t x y) (a x y) R (p (F (a x y) x y))

def roundCost (b C c u : ℕ) := C + allowance b b*c + 6*b^2*(u + 2*C + 2)^2

variable [∀ i, Fintype (T i)] [Fintype X] [Fintype Y]

theorem play (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (hF : ∀ t, Protocol (F t) C) (hb : ∀ x y, BS (fun t => F t x y) b)
    (hr : Reduced F b u) (p : Bool → ℕ) (hp : p false + p true ≤ n+1)
    (h : Held F a U V R z p) :
    On (fun x y => F (a x y) x y) U V (n*roundCost b C c u) := by
  induction n generalizing U V R z p with
  | zero =>
    refine ⟨_,.leaf (decide (0 < p true)) _,fun x hx y hy => ?_⟩
    have he := (h x hx y hy).2.positive
    change decide (0 < p true) = F (a x y) x y
    cases ht : F (a x y) x y <;> rw [ht] at he
    · exact decide_eq_false (by omega)
    exact decide_eq_true he
  | succ n ih =>
    by_cases hf : 0 < p false
    · by_cases ht : 0 < p true
      · have he : (n+1)*roundCost b C c u =
            n*roundCost b C c u + allowance b b*c + 6*b^2*(u + 2*C + 2)^2 + C := by
          rw [Nat.succ_mul]
          unfold roundCost
          omega
        rw [he]
        refine (reveals_bit (hF z)).follow fun U' hu V' hv s hs => ?_
        refine ((reveal_certificate hF hb hr z R).restrict (subset_univ U')
          (subset_univ V')).follow fun U'' hu' V'' hv' J hj => ?_
        by_cases hne : U''.Nonempty ∧ V''.Nonempty
        · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hne
          have hj' := hj x hx y hy
          refine (query (J := J) (z := z) (R := R) ha
            (fun x hx y hy => (h x (hu (hu' hx)) y (hv (hv' hy))).1)
            (n := n*roundCost b C c u) ?_).mono
              (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj'.2.1) _)
          intro U₀ hu₀ V₀ hv₀ z' hz
          refine ih (R := R \ J) (z := z') (charge p s)
            (by have := charge_sum p s hf ht; omega) ?_
          intro x hx y hy
          have h₁ := hu₀ hx
          have h₂ := hv₀ hy
          obtain ⟨hz',hbud⟩ := h x (hu (hu' h₁)) y (hv (hv' h₂))
          refine ⟨hz x hx y hy,?_⟩
          rw [← hs x (hu' h₁) y (hv' h₂)]
          exact hbud.step hj'.1 (hj x h₁ y h₂).2.2 hz'
        exact ⟨_,.leaf false _,fun x hx y hy => (hne ⟨⟨x,hx⟩,⟨y,hy⟩⟩).elim⟩
      refine ⟨_,.leaf false _,fun x hx y hy => ?_⟩
      have he := (h x hx y hy).2.positive
      change false = F (a x y) x y
      cases ha' : F (a x y) x y
      · rfl
      exact (ht (ha' ▸ he)).elim
    refine ⟨_,.leaf true _,fun x hx y hy => ?_⟩
    have he := (h x hx y hy).2.positive
    change true = F (a x y) x y
    cases ha' : F (a x y) x y
    · exact (hf (ha' ▸ he)).elim
    rfl

theorem evaluate (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (hF : ∀ t, Protocol (F t) C) (hb : ∀ x y, BS (fun t => F t x y) b)
    (hr : Reduced F b u) :
    Protocol (fun x y => F (a x y) x y) (cost b C c u) := by
  apply finish_on
  by_cases hn : Nonempty X ∧ Nonempty Y
  · obtain ⟨⟨x⟩,⟨y⟩⟩ := hn
    refine play (z := a x y) (R := univ) (n := 2*b+1) ha hF hb hr
      (fun _ => b+1) (by omega) ?_
    intro x _ y _
    exact ⟨subset_univ _,fun B hB => Nat.lt_succ_of_le (hb x y _ B hB)⟩
  exact ⟨_,.leaf false _,fun x _ y _ => (hn ⟨⟨x⟩,⟨y⟩⟩).elim⟩

/-- The explicit alphabet bound costs at most 2b+1 iterations.
For b=0 this simplifies to the cost of a single public slice. -/
theorem private_sensitive (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (hF : ∀ t, Protocol (F t) C) (hb : ∀ x y, BS (fun t => F t x y) b) :
    Protocol (fun x y => F (a x y) x y) (cost b C c (explicitBits T b)) :=
  evaluate ha hF hb (all_tests F b)

end LogRank.PrivateDegree
