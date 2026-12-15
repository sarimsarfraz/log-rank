module

public import LogRank.MarkedPoly.Resample
public import LogRank.MarkedRows.Balanced
public import LogRank.MarkedRows.Rigidity

/-!
# Conditioning on earlier marked outputs

A scene chooses the two fresh indices, a deterministic union of
their parent slots and the decoder from marks to ordered records.
Only the letter sum is used to form the predicted union.
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

open MonoidRows
open MarkedRows (Scale GoodBook Balanced graph record listed)
open Stretched (small prob_mono_on prob_or absorb_exp)

variable {A I Δ : Type} [Fintype A] [AddCommMonoid A] [Fintype I] [DecidableEq I]
  [Fintype Δ] [Nonempty Δ]
  {μ : Law A} {K L : ℝ} {d D : ℕ} {book : Finset (I × A) → Finset A}

structure Scene (μ : Law A) (K L : ℝ) (D : ℕ) (book : Finset (I × A) → Finset A) where
  prior : Finset I
  j : I
  k : I
  slot : (I → A) → A → Finset I
  predict : A → A → Finset (I × A) → RecPair A (I × A)
  good : GoodBook μ K L D book
  balance : Balanced (draw μ I) (record μ K D) Prod.fst μ D L prior j k
  slots : (draw μ I).prob (fun t =>
    ¬ ((J μ K t.1 (t.2 j)).card ≤ D ∧ (J μ K t.1 (t.2 k)).card ≤ D ∧
      Disjoint (J μ K t.1 (t.2 j)) (J μ K t.1 (t.2 k)) ∧
      slot t.1 (t.2 j + t.2 k) = J μ K t.1 (t.2 j) ∪ J μ K t.1 (t.2 k))) ≤
    exp (-80*(D:ℝ))
  recovers : (draw μ I).prob (fun t =>
    let r := record μ K D t j
    let s := record μ K D t k
    predict r.1 s.1 (r.2 ∪ s.2) ≠ (r,s)) ≤ exp (-85*(D:ℝ))

theorem scene_exists (h : Scale d D (Fintype.card I) K L)
    (hh : log K ≤ 10^20*(D:ℝ)^3) (hs : small μ K d)
    (hb : MonoidHeat.WeakBound μ K d) (hdec : Decoder μ K)
    (hc : GoodBook μ K L D book) : Nonempty (Scene μ K L D book) := by
  obtain ⟨s,j,k,hb'⟩ := MarkedRows.balanced_records h hs hh
  obtain ⟨slot,hslot⟩ := MarkedRows.slot_exists h hs hb hdec
  obtain ⟨predict,hp⟩ := hc.recover
  exact ⟨s,j,k,slot,predict,hc,hb',hslot j k hb'.distinct,hp j k⟩

namespace Scene

variable (E : Scene μ K L D book)
  {B : A → Finset (A × A)} {ready : MarkedRows.Record I A → Prop}
  {single : MarkedRows.Record I A → Δ → ℂ} {joint : Pair I A → A × A → Δ → ℂ}

def pair (t : Pair I A) : RecPair A (I × A) :=
  (record μ K D t E.j,record μ K D t E.k)

def sum (t : Pair I A) : A := t.2 E.j + t.2 E.k

def positions (t : Pair I A) := E.slot t.1 (E.sum t)

def tag (t : Pair I A) := Inventory.incidence (graph (E.positions t) t.1)

def scheme (B : A → Finset (A × A)) (ready : MarkedRows.Record I A → Prop)
    (single : MarkedRows.Record I A → Δ → ℂ) (joint : Pair I A → A × A → Δ → ℂ) :
    Scheme A (I × A) (Pair I A) (E.prior → MarkedRows.Record I A) Δ where
  μ := μ
  ν := draw μ I
  prior := Heat.view (record μ K D) E.prior
  record := E.pair
  ready := univ.filter ready
  book := B
  predict := E.predict
  tag := E.tag
  single := single
  joint := joint

omit [Fintype Δ] [Nonempty Δ] in
theorem resample (hj : Fixed E.j E.k joint) :
    (E.scheme B ready single joint).Resample := by
  intro f
  let g (t : Pair I A) := f (Heat.view (record μ K D) E.prior t) (E.tag t) (joint t)
  refine E_redraw μ E.balance.distinct g ?_
  intro x y y' he hs
  have hp : Heat.view (record μ K D) E.prior (x,y) =
      Heat.view (record μ K D) E.prior (x,y') := by
    funext i
    have hi : y i = y' i := he i (fun eq => E.balance.left (eq ▸ i.property))
      (fun eq => E.balance.right (eq ▸ i.property))
    simp only [Heat.view,record,hi]
  have ht : E.tag (x,y) = E.tag (x,y') := by simp only [tag,positions,sum,hs]
  unfold g
  rw [hp,ht,hj x y y' he hs]

def accurate (t : Pair I A) :=
  let j := E.j
  let k := E.k
  let r := record μ K D t j
  let s := record μ K D t k
  ((J μ K t.1 (t.2 j)).card ≤ D ∧ (J μ K t.1 (t.2 k)).card ≤ D ∧
    Disjoint (J μ K t.1 (t.2 j)) (J μ K t.1 (t.2 k)) ∧
    E.positions t = J μ K t.1 (t.2 j) ∪ J μ K t.1 (t.2 k)) ∧
  E.predict r.1 s.1 (r.2 ∪ s.2) = (r,s)

theorem accurate_bound (h : Scale d D (Fintype.card I) K L) :
    (draw μ I).prob (fun t => ¬ E.accurate t) ≤ exp (-40*(D:ℝ)) := by
  have hh := (prob_or _ _ _).trans (add_le_add E.slots E.recovers)
  refine ((draw μ I).prob_mono fun t ht => not_and_or.mp ht).trans (hh.trans ?_)
  have hm : exp (-85*(D:ℝ)) ≤ exp (-80*D) := exp_le_exp.mpr (by linarith only [h.D1])
  exact (add_le_add le_rfl hm).trans ((two_mul _).symm.le.trans
    (absorb_exp (by linarith only [h.large])))

omit [Fintype A] [AddCommMonoid A] [Fintype I] [DecidableEq I] in
lemma graph_disjoint {s t : Finset I} (hst : Disjoint s t) (x : I → A) :
    Disjoint (graph s x) (graph t x) :=
  disjoint_left.mpr fun _ hs ht => disjoint_left.mp hst
    (MarkedRows.mem_graph.mp hs).1 (MarkedRows.mem_graph.mp ht).1

theorem tag_eq {t : Pair I A} (ht : E.accurate t) :
    E.tag t = Inventory.incidence ((E.pair t).1.2 ∪ (E.pair t).2.2) := by
  rw [tag,ht.1.2.2.2,MarkedRows.graph_union]
  simp only [pair,MarkedRows.record_snd,MarkedRows.marks_of_le ht.1.1,
    MarkedRows.marks_of_le ht.1.2.1]

theorem code_eq {t : Pair I A} (ht : E.accurate t) :
    code (E.pair t) = E.tag t := by
  rw [E.tag_eq ht,code,show (fun a b : I × A => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (I × A)) from Subsingleton.elim _ _]
  refine Inventory.code_disjoint (e := marks (E.pair t)) ?_
  simp only [marks,pair,MarkedRows.record_snd,MarkedRows.marks_of_le ht.1.1,
    MarkedRows.marks_of_le ht.1.2.1]
  exact graph_disjoint ht.1.2.2.1 t.1

omit [Fintype Δ] [Nonempty Δ] in
theorem decode_eq {t : Pair I A} (ht : E.accurate t) :
    (E.scheme B ready single joint).decode (E.tag t) (labels (E.pair t)) = E.pair t := by
  have he : (univ.filter fun m => E.tag t m ≠ 0) = (E.pair t).1.2 ∪ (E.pair t).2.2 := by
    rw [E.tag_eq ht]
    apply Finset.ext
    intro m
    rw [mem_filter,and_iff_right (mem_univ _)]
    by_cases hm : m ∈ (E.pair t).1.2 ∪ (E.pair t).2.2 <;>
      simp only [Inventory.incidence,hm,ite_true,ite_false] <;> decide
  rw [Scheme.decode,he]
  exact ht.2

end Scene

end LogRank.MarkedPoly
