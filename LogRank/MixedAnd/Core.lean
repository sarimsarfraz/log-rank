module
public import LogRank.MixedAnd.Spec
public import LogRank.MixedAnd.Linear
public import LogRank.MixedSampling.Spec
public import LogRank.Fractional.Matching.Public

/-!
# The public state of a mixed AND problem

Only the current rectangle and anchor are common knowledge.
The coefficient matrices are used on rectangles where their supports
are present. A zero coefficient on that rectangle can stay in the
dictionary with zero weight, avoiding any need to delete it.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset
open scoped Classical


open Fractional MixedSampling

variable {I X Y A : Type} [DecidableEq I]


def active (P : X → Finset I) (U : Finset X) (s : Finset I) : Finset X :=
  U.filter fun x => s ⊆ P x

lemma mem_active {P : X → Finset I} {U : Finset X} {s : Finset I} {x : X} :
    x ∈ active P U s ↔ x ∈ U ∧ s ⊆ P x := mem_filter

lemma active_mono (P : X → Finset I) {U U' : Finset X} (hu : U' ⊆ U) (s : Finset I) :
    active P U' s ⊆ active P U s :=
  filter_subset_filter _ hu

lemma active_le (P : X → Finset I) (U : Finset X) (s : Finset I) :
    active P U s ⊆ U := filter_subset _ _

lemma active_sdiff (P : X → Finset I) (U : Finset X) (W s : Finset I) :
    active P (active P U W) (s \ W) ⊆ active P U s := by
  intro x hx
  obtain ⟨h,hx⟩ := mem_active.mp hx
  obtain ⟨hu,hw⟩ := mem_active.mp h
  refine mem_active.mpr ⟨hu,fun i hi => ?_⟩
  by_cases he : i ∈ W
  · exact hw he
  exact hx (mem_sdiff.mpr ⟨hi,he⟩)

structure Game (I X Y A : Type) where
  K : Finset A
  T : A → Finset I
  P : X → Finset I
  Q : Y → Finset I
  F : Finset I → X → Y → Bool

def Game.out (G : Game I X Y A) (x : X) (y : Y) := G.F (G.P x ∩ G.Q y) x y

def Game.evaluates (G : Game I X Y A) (c B : ℕ) : Prop :=
  ∀ Z, Covered G.K G.T Z B → Slice G.P G.Q G.F c Z

def weight (P : X → Finset I) (Q : Y → Finset I) (U : Finset X) (V : Finset Y)
    (s : Finset I) (H : Matrix X Y ℝ) : ℕ :=
  rankOn H (active P U s) (active Q V s)

structure Node (G : Game I X Y A) where
  U : Finset X
  V : Finset Y
  Z : Finset I
  S : Finset (Finset I)
  H : Finset I → Matrix X Y ℝ
  knownL : ∀ x ∈ U, Z ⊆ G.P x
  knownR : ∀ y ∈ V, Z ⊆ G.Q y
  card : S.card ≤ G.K.card
  positive : ∀ s ∈ S, s.Nonempty
  label : ∀ s ∈ S, ∃ a ∈ G.K, s ⊆ G.T a
  eval : ∀ x ∈ U, ∀ y ∈ V, ∀ W, W ⊆ G.P x → W ⊆ G.Q y →
    sign (G.F (Z ∪ W) x y) =
      sign (G.F Z x y) + ∑ s ∈ S with s ⊆ W, H s x y

namespace Node
variable {G : Game I X Y A} (N : Node G)

def w (u : Finset X) (v : Finset Y) (s : Finset I) :=
  weight G.P G.Q u v s (N.H s)

def mass (u : Finset X) (v : Finset Y) := ∑ s ∈ N.S, N.w u v s

def L := N.mass N.U N.V

def freq (D : Finset I) := ∑ s ∈ N.S with D ⊆ s, N.w N.U N.V s

def Smooth (d : ℕ) : Prop :=
  ∀ D, Difference N.S (t d) D → 2 * M d * N.freq D ≤ N.L

def covered (b : ℕ) := Covered G.K G.T N.Z b

def narrow {u : Finset X} {v : Finset Y} (hu : u ⊆ N.U) (hv : v ⊆ N.V) : Node G :=
  { N with
    U := u
    V := v
    knownL := fun x hx => N.knownL x (hu hx)
    knownR := fun y hy => N.knownR y (hv hy)
    eval := fun x hx y hy => N.eval x (hu hx) y (hv hy) }

variable {u : Finset X} {v : Finset Y}

lemma w_mono (hu : u ⊆ N.U) (hv : v ⊆ N.V) (s : Finset I) :
    N.w u v s ≤ N.w N.U N.V s :=
  rankOn_mono _ (active_mono _ hu _) (active_mono _ hv _)

lemma mass_le (hu : u ⊆ N.U) (hv : v ⊆ N.V) : N.mass u v ≤ N.L :=
  sum_le_sum fun s _ => N.w_mono hu hv s

lemma strips (hu : u ⊆ N.U) (hv : v ⊆ N.V) :
    N.mass u N.V + N.mass N.U v ≤ N.L + N.mass u v := by
  unfold L mass
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun s _ =>
    rank_strips _ (active_mono _ hu _) (active_mono _ hv _)

lemma freq_empty : N.freq ∅ = N.L := by simp [freq,L,mass]

lemma freq_le (D : Finset I) : N.freq D ≤ N.L :=
  sum_le_sum_of_subset (filter_subset _ _)

lemma absent {D : Finset I} (hu : u ⊆ N.U) (hv : v ⊆ N.V)
    (h : ∀ x ∈ u, ∀ y ∈ v, ¬ (D ⊆ G.P x ∧ D ⊆ G.Q y)) :
    N.mass u v + N.freq D ≤ N.L := by
  unfold mass freq
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  split
  next hs =>
    have he : N.w u v s = 0 := by
      apply (rank_zero_iff _ _ _).mpr
      intro x hx y hy
      obtain ⟨hx,hp⟩ := mem_active.mp hx
      obtain ⟨hy,hq⟩ := mem_active.mp hy
      exact (h x hx y hy ⟨hs.trans hp,hs.trans hq⟩).elim
    rw [he,zero_add]
  next => simpa using N.w_mono hu hv s

lemma zero {c : ℕ} (h : N.L = 0) (hs : Slice G.P G.Q G.F c N.Z) :
    On G.out N.U N.V c := by
  obtain ⟨g,hg,he⟩ := hs
  refine ⟨g,hg,fun x hx y hy => ?_⟩
  have hp := N.knownL _ hx
  have hq := N.knownR _ hy
  rw [he x y hp hq]
  have hw (s) (hs : s ∈ N.S) : N.w N.U N.V s = 0 := by
    have hv : N.w N.U N.V s ≤ N.L := single_le_sum (f := N.w N.U N.V)
      (fun _ _ => Nat.zero_le _) hs
    omega
  have ht := N.eval x hx y hy (G.P x ∩ G.Q y) inter_subset_left inter_subset_right
  have hz : (∑ s ∈ N.S with s ⊆ G.P x ∩ G.Q y, N.H s x y) = 0 := by
    apply sum_eq_zero
    intro s hs
    obtain ⟨hs,h⟩ := mem_filter.mp hs
    exact (rank_zero_iff _ _ _).mp (hw s hs) x (mem_active.mpr ⟨hx,h.trans inter_subset_left⟩)
      y (mem_active.mpr ⟨hy,h.trans inter_subset_right⟩)
  rw [hz,add_zero,union_eq_right.mpr (subset_inter hp hq)] at ht
  unfold Game.out
  cases h₁ : G.F N.Z x y <;> cases h₂ : G.F (G.P x ∩ G.Q y) x y <;>
    first | rfl | norm_num [sign,h₁,h₂] at ht

end Node
end LogRank.MixedAnd
