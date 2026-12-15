module
public import LogRank.PrivateWalk.Dictionary

/-! One protocol for arbitrarily many private lists and input rows. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


/-- Keep one row for each label, then one column for each induced
partition of those rows. Bob can restore all private output values. -/
theorem assemble [Finite I] {f : X → Y → Z} (label : X → I)
    (hl : ∀ x x', label x = label x' → ∀ y, f x y = f x' y)
    (h : ∀ {U V : Type} [Fintype U] [Fintype V] (p : U → X) (q : V → Y),
      BobProtocol (fun u v => f (p u) (q v)) d) : BobProtocol f d := by
  let A := Set.range label
  let _ : Fintype A := Fintype.ofFinite _
  let p (u : A) : X := u.property.choose
  let a : X → A := Set.rangeFactorization label
  let col (y : Y) (i j : A) := decide (f (p i) y = f (p j) y)
  let B := Set.range col
  let _ : Fintype B := Fintype.ofFinite _
  let q (v : B) : Y := v.property.choose
  let b : Y → B := Set.rangeFactorization col
  have hp (x : X) : label (p (a x)) = label x := (a x).property.choose_spec
  have hq (y : Y) : col (q (b y)) = col y := (b y).property.choose_spec
  let decode (z : Z) (y : Y) : Z :=
    if hz : ∃ u, f (p u) (q (b y)) = z then f (p hz.choose) y else z
  have he : (fun x y => decode (f (p (a x)) (q (b y))) y) = f := by
    funext x y
    have hu : ∃ u, f (p u) (q (b y)) = f (p (a x)) (q (b y)) := ⟨a x,rfl⟩
    rw [show decode _ _ = _ from dite_eq_left hu]
    apply Eq.trans _ (hl _ _ (hp x) y)
    have hh := congrFun (congrFun (hq y) hu.choose) (a x)
    simpa [col,hu.choose_spec,eq_comm] using hh
  have hh := ((h p q).precomp a b).map decode
  rwa [he] at hh

theorem arbitrary_dictionary [Fintype I] [AddCommGroup E] [Module ℝ E]
    (D : I → X → Bool) (L : Y → List (I × E)) (h : bounded D L k) :
    BobProtocol (fun x y => value D x (L y)) (budget (1+Nat.clog 2 (Fintype.card I)) k) := by
  apply assemble (fun x i => D i x)
  · intro x z hx y
    have hh (i : I) : D i x = D i z := congrFun hx i
    simp_rw [value,hh]
  intro U V _ _ p q
  exact dictionary (fun i u => D i (p u)) (fun v => L (q v)) (k := k)
    (fun u v => h (p u) (q v))

/-- In a bounded-depth tree Alice has only finitely many strategies,
even if her input comes from an infinite set. -/
theorem strategies {f : X → Y → Z} (h : BobProtocol f c) :
    ∃ (I : Type) (_ : Finite I) (label : X → I),
      ∀ x x', label x = label x' → ∀ y, f x y = f x' y := by
  induction h with
  | leaf v n => exact ⟨Unit,inferInstance,fun _ => (),fun _ _ _ _ => rfl⟩
  | alice q F n _ ih =>
    obtain ⟨A,ha,a,he⟩ := ih false
    obtain ⟨B,hb,b,hf⟩ := ih true
    refine ⟨Bool × A × B,inferInstance,fun x => (q x,a x,b x),?_⟩
    intro x z hx y
    obtain ⟨hq,h₁,h₂⟩ := Prod.mk.inj hx |>.imp_right Prod.mk.inj
    change F (q x) x y = F (q z) z y
    rw [hq]
    cases q z
    · exact he _ _ h₁ y
    · exact hf _ _ h₂ y
  | bob q F n _ ih =>
    obtain ⟨A,ha,a,he⟩ := ih false
    obtain ⟨B,hb,b,hf⟩ := ih true
    refine ⟨A × B,inferInstance,fun x => (a x,b x),?_⟩
    intro x z hx y
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hx
    change F (q y) x y = F (q y) z y
    cases q y
    · exact he _ _ h₁ y
    · exact hf _ _ h₂ y

/-- No cardinality restriction on either player. Bob's identity,
initial time and final time are private and need not have a uniform bound. -/
theorem arbitrary_displacement [AddCommGroup E] [Module ℝ E]
    (s : ℕ → X → Y → E) (u v : Y → ℕ)
    (hs : BobProtocol (fun x (z : ℕ × Y) => s (z.1+1) x z.2 - s z.1 x z.2) c)
    (hle : ∀ y, u y ≤ v y) (hh : ∀ x y, (heights s (u y) (v y) x y).card ≤ k) :
    BobProtocol (fun x y => delta s (u y) (v y) x y) (budget c k) := by
  obtain ⟨I,hI,a,ha⟩ := strategies hs
  apply assemble a
  · intro x z hx y
    have he (j : ℕ) : s j x y - s 0 x y = s j z y - s 0 z y := by
      rw [← sum_range_sub (fun i => s i x y),← sum_range_sub (fun i => s i z y)]
      exact sum_congr rfl fun i _ => ha x z hx (i,y)
    unfold delta
    rw [← sub_sub_sub_cancel_right _ _ (s 0 x y),he,he,sub_sub_sub_cancel_right]
  intro A B _ _ p q
  let m := univ.sup fun b => v (q b)
  have hm (b : B) : v (q b) ≤ m := le_sup (f := fun b => v (q b)) (mem_univ b)
  let U (b : B) : Fin (m+1) := ⟨u (q b),Nat.lt_succ_of_le ((hle _).trans (hm b))⟩
  let V (b : B) : Fin (m+1) := ⟨v (q b),Nat.lt_succ_of_le (hm b)⟩
  let g (i : ℕ) (a : A) (b : B) := s i (p a) (q b)
  have hp : PrivateSteps g m c := hs.precomp p (fun (z : Fin m × B) => (z.1.val,q z.2))
  exact (displacement hp U V (k := k) (S := univ) (T := univ)
    (fun b _ => hle (q b)) (fun a _ b _ => hh (p a) (q b))).univ

/-- Every admissible finite word is available to Bob in one protocol. -/
abbrev Words (D : I → X → Bool) (E : Type) [AddCommGroup E]
    (k : ℕ) :=
  {L : List (I × E) // ∀ x, ((Icc 0 L.length).image (fun j => value D x (L.take j))).card ≤ k}

theorem universal [Fintype I] [AddCommGroup E] [Module ℝ E]
    (D : I → X → Bool) (k : ℕ) :
    BobProtocol (fun x (L : Words D E k) => value D x L.val)
      (constant k * Nat.clog 2 (2+Fintype.card I) ^ max 2 k) :=
  (arbitrary_dictionary D (fun L : Words D E k => L.val)
    (k := k) (fun x L => L.property x)).mono (budget_le _ _)

end LogRank.PrivateWalk
