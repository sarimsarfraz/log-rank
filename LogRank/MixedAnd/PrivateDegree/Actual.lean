module
public import LogRank.MixedAnd.PrivateDegree.Play

/-!
# Counting only attainable coordinate values

A binary protocol with public leaf labels can realize at most 2^c
values. Restrict to those values, allowing even infinite original
alphabets. The restriction does not increase block sensitivity.
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset
open scoped Classical

variable {I X Y Z Z' : Type} {T T' : I → Type} {b c C : ℕ}

lemma map_value {f : X → Y → Z} (h : ValueProtocol f c) (u : Z → Z') :
    ValueProtocol (fun x y => u (f x y)) c := by
  induction h with
  | leaf v n => exact .leaf (u v) n
  | alice q H n _ ih => exact .alice q (fun i x y => u (H i x y)) n ih
  | bob q H n _ ih => exact .bob q (fun i x y => u (H i x y)) n ih

variable [Fintype X] [Fintype Y]

def values (f : X → Y → Z) := univ.image fun p : X × Y => f p.1 p.2

lemma mem_values (f : X → Y → Z) (x : X) (y : Y) : f x y ∈ values f :=
  mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩

lemma card_values {f : X → Y → Z} (h : ValueProtocol f c) : (values f).card ≤ 2^c := by
  induction h with
  | leaf v n =>
    refine le_trans (card_le_card (t := {v}) ?_) ?_
    · intro w hw
      obtain ⟨p,_,rfl⟩ := mem_image.mp hw
      exact mem_singleton_self _
    rw [card_singleton]
    exact one_le_pow₀ (by decide)
  | alice q H n _ ih =>
    refine le_trans (card_le_card (t := values (H true) ∪ values (H false)) ?_)
      ((card_union_le ..).trans ?_)
    · intro w hw
      obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hw
      change H (q x) x y ∈ _
      cases q x
      · exact mem_union_right _ (mem_values ..)
      exact mem_union_left _ (mem_values ..)
    rw [pow_succ,mul_two]
    exact Nat.add_le_add (ih true) (ih false)
  | bob q H n _ ih =>
    refine le_trans (card_le_card (t := values (H true) ∪ values (H false)) ?_)
      ((card_union_le ..).trans ?_)
    · intro w hw
      obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hw
      change H (q y) x y ∈ _
      cases q y
      · exact mem_union_right _ (mem_values ..)
      exact mem_union_left _ (mem_values ..)
    rw [pow_succ,mul_two]
    exact Nat.add_le_add (ih true) (ih false)

variable [Fintype I]

lemma BS.restrict {f : (∀ i, T i) → Bool} (h : BS f b) (ι : ∀ i, T' i → T i) :
    BS (fun z => f (fun i => ι i (z i))) b := by
  intro z A ha
  refine h (fun i => ι i (z i)) A ⟨ha.1,fun s hs => ?_⟩
  obtain ⟨hsub,u,hu,hn⟩ := ha.2 s hs
  refine ⟨hsub,fun i => ι i (u i),?_,hn⟩
  intro i hi
  exact hu (mem_change.mpr fun he => mem_change.mp hi (congrArg (ι i) he))

def queryBits (m c b : ℕ) := b*(Nat.clog 2 (m+1) + c)

lemma explicit_le [∀ i, Fintype (T i)] (hc : ∀ i, Fintype.card (T i) ≤ 2^c) (b : ℕ) :
    explicitBits T b ≤ queryBits (Fintype.card I) c b := by
  refine Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow ?_)
  rw [Fintype.card_sigma,pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))
  rw [Nat.succ_mul]
  refine Nat.add_le_add ?_ (one_le_pow₀ (by decide))
  rw [← card_univ,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => hc i

variable [DecidableEq I] {F : (∀ i, T i) → X → Y → Bool} {a : X → Y → ∀ i, T i}

/-- To use a finite-alphabet reduction, it suffices to establish it for
one small subset of each original alphabet chosen by the protocols. -/
theorem via_values {u : ℕ} (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (hF : ∀ t, Protocol (F t) C) (hb : ∀ x y, BS (fun t => F t x y) b)
    (hred : ∀ S : ∀ i, Finset (T i), (∀ i, Fintype.card (S i) ≤ 2^c) →
      Reduced (fun t : ∀ i, S i => F (fun i => (t i).val)) b u) :
    Protocol (fun x y => F (a x y) x y) (cost b C c u) := by
  by_cases hn : Nonempty X ∧ Nonempty Y
  · obtain ⟨⟨x₀⟩,⟨y₀⟩⟩ := hn
    let S (i : I) := values (fun x y => a x y i)
    let H (z : ∀ i, S i) := F (fun i => (z i).val)
    let t (x : X) (y : Y) (i : I) : S i := ⟨a x y i,mem_values (fun x y => a x y i) x y⟩
    have ht (i : I) : ValueProtocol (fun x y => t x y i) c := by
      let cast (v : T i) : S i := if h : v ∈ S i then ⟨v,h⟩ else t x₀ y₀ i
      convert map_value (ha i) cast using 1
      funext x y
      have hm : a x y i ∈ S i := (t x y i).property
      simp [cast,hm,t]
    have hs (i : I) : Fintype.card (S i) ≤ 2^c := by
      rw [Fintype.card_coe]
      exact card_values (ha i)
    exact evaluate (a := t) (F := H) ht (fun _ => hF _)
      (fun x y => (hb x y).restrict (fun i (v : S i) => v.val)) (hred S hs)
  apply finish_on
  exact ⟨_,.leaf false _,fun x _ y _ => (hn ⟨⟨x⟩,⟨y⟩⟩).elim⟩

/-- The only alphabet cost comes from the protocols for the actual
coordinates. No finiteness assumption on T is needed here. -/
theorem private_sensitive_actual (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (hF : ∀ t, Protocol (F t) C) (hb : ∀ x y, BS (fun t => F t x y) b) :
    Protocol (fun x y => F (a x y) x y) (cost b C c (queryBits (Fintype.card I) c b)) := by
  refine via_values ha hF hb fun S hs z R => ?_
  refine ⟨_,Subset.rfl,(card_near z R b).trans ?_,fun _ _ _ _ h => h⟩
  exact Nat.pow_le_pow_right (by decide) (explicit_le hs b)

end LogRank.PrivateDegree
