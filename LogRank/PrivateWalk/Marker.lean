module
public import LogRank.PrivateWalk.Read
public import LogRank.PrivateWalk.Space

/-! Two nested traces chosen using witnesses at opposite ends. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered SpanWalk
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


variable [AddCommGroup E] {s : ℕ → X → Y → E} {w : Test E} {y : Y}
  {τ : Times l r k} {F : Book A n}

def Minimal (w : Test E) (s : ℕ → X → Y → E) (y : Y)
    (A : Finset X) (a : ℕ) (τ : Times l r k) : Prop :=
  ∀ σ : Times l r k, radius a σ < radius a τ → ∀ x ∈ A, ¬passes w s σ x y

omit [AddCommGroup E] in
lemma minimal_tuple (a : ℕ) (h : ∃ x ∈ A, Event w s k l r x y) :
    ∃ τ : Times l r k, Minimal w s y A a τ ∧ ∃ x ∈ A, passes w s τ x y := by
  let L := univ.filter fun τ : Times l r k => ∃ x ∈ A, passes w s τ x y
  obtain ⟨x,hx,σ,hσ⟩ := h
  obtain ⟨τ,hτ,ht⟩ := exists_min_image L (radius a)
    ⟨σ,mem_filter.mpr ⟨mem_univ _,x,hx,hσ⟩⟩
  refine ⟨τ,?_,(mem_filter.mp hτ).2⟩
  intro u hu z hz hz'
  exact hu.not_ge (ht u (mem_filter.mpr ⟨mem_univ _,z,hz,hz'⟩))

omit [AddCommGroup E] in
lemma Minimal.restrict (h : Minimal w s y A a τ) (hu : U ⊆ A) : Minimal w s y U a τ :=
  fun u h' x hx => h u h' x (hu hx)

lemma Offers.marker (hF : Offers F w s m k)
    (hshift : ∀ z b, w k (fun i => z i - b) ↔ w k z)
    (ha : a ∈ Icc l r) (hr : r ≤ m)
    (hmin : Minimal w s y A a τ) {x : X} (hx : x ∈ A) (he : passes w s τ x y) :
    ∃ U ∈ F.sets, x ∈ U ∧ Marker w s k l r a U {y} ∧
      ∀ u ∈ U, passes w s τ u y := by
  obtain ⟨U,hu,hx',hf⟩ := hF.2.2 l r a ha hr y τ hmin x hx
  dsimp only at hf
  have hh (z : X) (hz : z ∈ U) : w k (record s a τ z y) := by
    rw [hf z hz]
    exact (hshift _ (s a x y)).mpr he
  refine ⟨U,hu,hx',⟨ha,τ,⟨fun _ => record s a τ x y,?_⟩,?_⟩,?_⟩
  · intro z hz j hj
    rw [mem_singleton.mp hj]
    exact hf z hz
  · intro z hz j hj
    rw [mem_singleton.mp hj]
    exact hh z hz
  exact fun z hz => (hshift _ (s a z y)).mp (hh z hz)

end LogRank.PrivateWalk
