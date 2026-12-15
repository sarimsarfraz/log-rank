module
public import LogRank.IteratedTrace.Game
public import LogRank.IteratedTrace.Fuel

/-! A single column label followed by one row bit. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}

open Trace
variable [NeZero k] [Fintype I]

def Reply (D : I → Finset X) (k : ℕ) [NeZero k] (F : X → Y → ℝ)
    (h : ℕ) (A : Finset X) (Q : Finset Y) (V : Space X) :=
  Column F A Q ∨ ∃ J : Fin k → I, (∀ i, (A ∩ D (J i)).Nonempty) ∧
    ∀ b, Ready D k F h (side A (D ∘ J) b) Q (cut V A (D ∘ J))

theorem choose (hp : Ready D k F (h+1) S T V) (ha : A ⊆ S) (hn : A.Nonempty) :
    Cover T (2^logs (Fintype.card I ^ k)) (fun Q => Reply D k F h A Q V) := by
  let Z := T.filter fun y => Flat (column F y) A
  let B := univ.filter fun (J : Fin k → I) => ∀ i, (A ∩ D (J i)).Nonempty
  let W (J : Fin k → I) := T.filter (fun y =>
    ∀ b, Play D k (column F y) h (side A (D ∘ J) b) (cut V A (D ∘ J)))
  refine ⟨insert Z (B.image W),?_,?_,?_⟩
  · apply (card_insert_le ..).trans
    have he : (B.image W).card ≤ Fintype.card I ^ k := by
      apply card_image_le.trans
      apply (card_filter_le ..).trans
      simp
    exact le_trans (Nat.add_le_add_right he 1) (lt_logs _)
  · intro Q hQ
    rcases mem_insert.mp hQ with rfl|hq
    · obtain ⟨a,h₀⟩ := hn
      refine Or.inl ⟨F a,?_⟩
      intro x hx y hy
      obtain ⟨z,hz⟩ := (mem_filter.mp hy).2
      exact (hz x hx).trans (hz a h₀).symm
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hq
    exact Or.inr ⟨J,(mem_filter.mp hJ).2,fun b _ hy => (mem_filter.mp hy).2 b⟩
  intro y hy
  rcases (hp y hy).2 A ha hn with hc|⟨J,hJ,hf⟩
  · exact ⟨Z,mem_insert_self ..,mem_filter.mpr ⟨hy,hc⟩⟩
  exact ⟨W J,mem_insert_of_mem (mem_image_of_mem W (mem_filter.mpr ⟨mem_univ J,hJ⟩)),
    mem_filter.mpr ⟨hy,hf⟩⟩

variable [Fintype X]

def Position (m q r h t : ℕ) (V : Space X) (S : Finset X) :=
  Fuel m t (dim V S) ∧ dim V S < q^h*(r+1)

def Solves (D : I → Finset X) (k : ℕ) [NeZero k] (F : X → Y → ℝ)
    (q r h t c : ℕ) :=
  ∀ {V S T}, Ready D k F h S T V → Position (k*q) q r h t V S → BobOn F S T c

theorem Position.after_cut (hs : Position (k*q) q r (h+1) t V S)
    (hq : 1 ≤ q) (ha : A ⊆ S) (L : Fin k → Finset X)
    (hh : ∀ i, ¬ Low V S (k*q) (A ∩ L i)) (B : Finset X) :
    Position (k*q) q r h t (cut V A L) B := by
  have hm := (Nat.mul_le_mul_left q (dim_le _ B)).trans
    (cut_small ha L (NeZero.pos _) hh)
  refine ⟨hs.1.mono (le_trans (Nat.le_mul_of_pos_left _ hq) hm),?_⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
  apply lt_of_le_of_lt hm
  rw [← mul_assoc,← pow_succ']
  exact hs.2

theorem high (hp : Ready D k F (h+1) S T V) (hs : Position (k*q) q r (h+1) t V S)
    (hq : 1 ≤ q) (ha : A ⊆ S)
    (hh : ∀ i, (A ∩ D i).Nonempty → ¬ Low V S (k*q) (A ∩ D i))
    (rec : Solves D k F q r h t c) :
    BobOn F A T (c+1+logs (Fintype.card I ^ k)) := by
  by_cases hn : A.Nonempty
  swap
  · exact ⟨_,.leaf (fun _ => 0) _,fun x hx => (hn ⟨x,hx⟩).elim⟩
  apply (choose hp ha hn).bob
  rintro Q (hf|⟨J,hJ,hp'⟩)
  · exact hf.protocol _
  exact split (L := D ∘ J) fun b => rec (hp' b)
    (hs.after_cut hq ha (D ∘ J) (fun i => hh _ (hJ i)) _)

end LogRank.IteratedTrace
