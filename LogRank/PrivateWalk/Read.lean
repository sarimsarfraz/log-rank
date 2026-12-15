module
public import LogRank.PrivateWalk.Request
public import LogRank.PrivateWalk.Leaves

/-! Public trace families for all minimum-radius witnesses. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered SpanWalk
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


variable [AddCommGroup E] {s : ℕ → X → Y → E} {w : Test E} {y : Y}

def Reads (F : Book A D) (w : Test E) (s : ℕ → X → Y → E) (m k : ℕ) : Prop :=
  ∀ l r, l ≤ r → r ≤ m → ∀ y, Quiet w s k l r A {y} →
    F.fixes (fun x => delta s l r x y)

def Increments (G : Book A c) (s : ℕ → X → Y → E) (m : ℕ) : Prop :=
  ∀ i < m, ∀ y, G.fixes (fun x => delta s i (i+1) x y)

lemma lower_book [Fintype Y] (hlow : PrivateWalk.Lower w s m k D) (A : Finset X) :
    ∃ F : Book A D, Reads F w s m k := by
  obtain ⟨F,hF⟩ := Book.projections (hlow A)
  refine ⟨F,?_⟩
  intro l r hl hr y hq
  let t : Request m Y :=
    (y,⟨l,Nat.lt_succ_of_le (hl.trans hr)⟩,⟨r,Nat.lt_succ_of_le hr⟩)
  exact hF t (mem_filter.mpr ⟨mem_univ _,hl,hq⟩)

lemma step_book (hs : PrivateSteps s m c) (A : Finset X) :
    ∃ G : Book A c, Increments G s m := by
  obtain ⟨G,hG⟩ := Book.leaves hs A
  exact ⟨G,fun i hi y => hG (⟨i,hi⟩,y)⟩

variable {F : Book A D} {G : Book A c}

lemma read_coordinate (hF : Reads F w s m k) (hG : Increments G s m)
    {τ : Times l r k} (ha : a ∈ Icc l r) (hr : r ≤ m)
    (h : ∀ σ : Times l r k, radius a σ < radius a τ →
      ∀ x ∈ A, ¬passes w s σ x y) (i : Fin k) :
    ((Book.pad F).combine (Book.pad G)).fixes (fun x => record s a τ x y i) := by
  have hb : ∀ σ : Times l r k, radius a σ < radius a τ →
      ∀ x ∈ A, ∀ z ∈ ({y}:Finset Y), ¬passes w s σ x z := by
    intro σ hσ x hx z hz
    rw [mem_singleton.mp hz]
    exact h σ hσ x hx
  let j := (τ i).val
  have h₁ := mem_Icc.mp ha
  have h₂ : l ≤ j ∧ j ≤ r := mem_Icc.mp (τ i).property
  have h₃ : j-a+(a-j) ≤ radius a τ :=
    le_sup (f := fun z => (τ z).val - a + (a - (τ z).val)) (mem_univ i)
  change ((Book.pad F).combine (Book.pad G)).fixes (fun x => delta s a j x y)
  rcases lt_trichotomy a j with he|he|he
  · have hq : Quiet w s k a (j-1) A {y} :=
      inside hb h₁.1 (by omega) (by omega) (by intro z hz hz'; omega)
    have hl := hF a (j-1) (by omega) (by omega) y hq
    have hu := hG (j-1) (by omega) y
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hu
    have hh := hl.pad.both hu.pad (fun u v => v + u)
    simpa only [delta,sub_add_sub_cancel] using hh
  · subst a
    simpa only [delta,sub_self] using
      ((Book.constant F (0:E)).both (Book.constant G (0:E)) (fun _ _ => (0:E)))
  have hq : Quiet w s k (j+1) a A {y} :=
    inside hb (by omega) h₁.2 (by omega) (by intro z hz hz'; omega)
  have hl := hF (j+1) a he (by omega) y hq
  have hu := hG j (by omega) y
  have hh := hl.pad.both hu.pad (fun u v => -(u + v))
  simpa only [delta,sub_add_sub_cancel,neg_sub] using hh

def traceCost (c k D : ℕ) := (D+1+(c+1))*k+1

def Offers (F : Book A n) (w : Test E) (s : ℕ → X → Y → E) (m k : ℕ) : Prop :=
  A ∈ F.sets ∧ Reads F w s m k ∧
    ∀ l r a, a ∈ Icc l r → r ≤ m → ∀ (y : Y) (τ : Times l r k),
      (∀ σ : Times l r k, radius a σ < radius a τ → ∀ x ∈ A, ¬passes w s σ x y) →
      F.fixes (fun x => record s a τ x y)

theorem offer [Fintype Y] (hs : PrivateSteps s m c)
    (hlow : PrivateWalk.Lower w s m k D) (hk : 1 ≤ k) (A : Finset X) :
    ∃ L : Book A (traceCost c k D), Offers L w s m k := by
  obtain ⟨F,hF⟩ := lower_book hlow A
  obtain ⟨G,hG⟩ := step_book hs A
  let H := (Book.pad F).combine (Book.pad G)
  refine ⟨Book.pad (H.repeated k),mem_insert_self _ _,?_,?_⟩
  · intro l r hl hr y hq
    have hf : H.fixes (fun x => delta s l r x y) :=
      (hF l r hl hr y hq).pad.both (Book.constant G (0:E)) (fun z _ => z)
    have hu := Book.collect (F := H) (fun x (_ : Fin k) => delta s l r x y) (fun _ => hf)
    exact (hu.map (fun z => z ⟨0,hk⟩)).pad
  intro l r a ha hr y τ hh
  exact (Book.collect (F := H) _ (read_coordinate hF hG ha hr hh)).pad

end LogRank.PrivateWalk
