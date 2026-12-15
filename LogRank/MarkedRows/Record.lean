module
public import LogRank.MarkedRows.Spec

/-!
# The slot-set representation

Graph operations preserve the input indices. Consequently the marked
set specifies the underlying set of indices and the values there.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law MonoidRows Heat Finset Real
open scoped Classical

variable {I A : Type} {s t : Finset I} {x y : I → A} {D : ℕ}

lemma mem_graph {z : I × A} : z ∈ graph s x ↔ z.1 ∈ s ∧ z.2 = x z.1 := by
  rw [graph,mem_image]
  exact ⟨by rintro ⟨i,hi,rfl⟩; exact ⟨hi,rfl⟩,
    fun h => ⟨z.1,h.1,Prod.ext rfl h.2.symm⟩⟩

lemma graph_card (s : Finset I) (x : I → A) : (graph s x).card = s.card :=
  card_image_of_injOn fun _ _ _ _ h => congrArg Prod.fst h

lemma graph_union [DecidableEq I] (s t : Finset I) (x : I → A) :
    graph (s ∪ t) x = graph s x ∪ graph t x := by
  ext z
  simp only [mem_graph,mem_union,or_and_right]

lemma graph_indices [DecidableEq I] (s : Finset I) (x : I → A) :
    (graph s x).image Prod.fst = s := by
  ext i
  rw [mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (mem_graph.mp hz).1
  exact fun h => ⟨(i,x i),mem_graph.mpr ⟨h,rfl⟩,rfl⟩

lemma graph_mono (h : s ⊆ t) (x : I → A) : graph s x ⊆ graph t x := by
  intro z hz
  exact mem_graph.mpr ⟨h (mem_graph.mp hz).1,(mem_graph.mp hz).2⟩

lemma graph_eq (he : ∀ i ∈ s, x i = y i) : graph s x = graph s y := by
  ext z
  simp only [mem_graph]
  exact and_congr_right fun h => by rw [he _ h]

lemma of_graph_eq (he : graph s x = graph t y) : s = t ∧ ∀ i ∈ s, x i = y i := by
  have h : s = t := by rw [← graph_indices s x,he,graph_indices]
  subst t
  exact ⟨rfl,fun i hi => (mem_graph.mp (he ▸
    (mem_graph.mpr ⟨hi,rfl⟩ : (i,x i) ∈ graph s x) : (i,x i) ∈ graph s y)).2⟩

lemma graph_of_subset [DecidableEq I] {U : Finset (I × A)} (h : U ⊆ graph s x) :
    graph (U.image Prod.fst) x = U := by
  ext z
  rw [mem_graph,mem_image]
  constructor
  · rintro ⟨⟨w,hw,he⟩,hz⟩
    have heq : z = w := Prod.ext he.symm
      (hz.trans ((congrArg x he).symm.trans (mem_graph.mp (h hw)).2.symm))
    rwa [heq]
  exact fun hz => ⟨⟨z,hz,rfl⟩,(mem_graph.mp (h hz)).2⟩

lemma marks_of_le (h : s.card ≤ D) (x : I → A) : marks D s x = graph s x :=
  ite_eq_left h

lemma marks_card (D : ℕ) (s : Finset I) (x : I → A) : (marks D s x).card ≤ D := by
  unfold marks
  split
  · rwa [graph_card]
  · simp

lemma marks_subset [Fintype I] (D : ℕ) (s : Finset I) (x : I → A) : marks D s x ⊆ graph univ x := by
  unfold marks
  split
  · exact graph_mono (subset_univ _) _
  · exact empty_subset _

variable [Fintype I] [DecidableEq I] [Fintype A] [AddCommMonoid A]
    (η : Law A) (K : ℝ) (D : ℕ)

lemma record_fst (t : (I → A) × (I → A)) (j : I) :
    (record η K D t j).1 = t.2 j := rfl

lemma record_snd (t : (I → A) × (I → A)) (j : I) :
    (record η K D t j).2 = marks D (J η K t.1 (t.2 j)) t.1 := rfl

lemma record_card (t : (I → A) × (I → A)) (j : I) :
    (record η K D t j).2.card ≤ D := marks_card _ _ _

lemma record_exchangeable (I : Type) [Fintype I] [DecidableEq I] :
    Exchangeable (draw η I) (record η K D) := by
  intro σ
  apply ext_E
  intro f
  rw [E_push,E_push]
  exact E_perm η σ (fun t => f (record η K D t))

lemma record_iid (I : Type) [Fintype I] [DecidableEq I] :
    (draw η I).push (fun t i => (record η K D t i).1) = η.samples I :=
  (coupling η I).right

end LogRank.MarkedRows
