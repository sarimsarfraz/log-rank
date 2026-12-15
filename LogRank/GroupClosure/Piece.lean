module

public import LogRank.GroupClosure.Maximal
public import LogRank.GroupClosure.Prune

/-!
# Vertices and stored pieces

Each vertex is a nonempty coordinate set carrying a label. An edge consists
of whole vertices. Its certified label has normalized character equal to
the product of the vertex characters on some admissible subgroup.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupClosure

open Filter Finset
open scoped Classical

variable {X : Model} {I : Type} [Fintype I] [DecidableEq I]

def parts (V : Finset (Finset I)) (e : Finset I) := V.filter (· ⊆ e)

def Aligned (V : Finset (Finset I)) (e : Finset I) : Prop :=
  ∀ v ∈ V, v ⊆ e ∨ Disjoint v e

def Equation (E : Event X I) (H : Region X) (g : Label X I)
    (T : Finset (Finset I)) (w : Finset I → Label X I) : Prop :=
  ∀ᶠ i in U, ∀ x, E i x → ∀ s ∈ H i,
    X.theta i (g i x) s = ∏ v ∈ T, X.theta i (w v i x) s

def SameKey (E : Event X I) (g h a b : Label X I) : Prop :=
  ∀ᶠ i in U, ∀ x, E i x →
    X.key i (g i x) + X.key i (h i x) = X.key i (a i x) + X.key i (b i x)

structure Blocks (E : Event X I) (V : Finset (Finset I)) (w : Finset I → Label X I) : Prop where
  nonempty : ∀ v ∈ V, v.Nonempty
  disjoint : ∀ v ∈ V, ∀ u ∈ V, v ≠ u → Disjoint v u
  coords : ∀ v ∈ V, OnCoords (w v) v
  supported : ∀ v ∈ V, Supported E (w v)

structure Piece (E : Event X I) (V : Finset (Finset I)) (w : Finset I → Label X I)
    (e : Finset I) (g : Label X I) : Prop where
  valid : Valid E g
  coords : OnCoords g e
  essential : ∀ j ∈ e, Essential E g j
  aligned : Aligned V e
  stored : ∃ H : Region X, Admissible H ∧ Equation E H g (parts V e) w

variable {E F : Event X I} {V : Finset (Finset I)} {w : Finset I → Label X I}
  {g h a b : Label X I} {e f : Finset I} {H D : Region X}

omit [Fintype I] [DecidableEq I] in
lemma Equation.shrink (h : Equation E H g V w) (hf : Refines F E) : Equation F H g V w :=
  (Eventually.and hf h).mono fun _ hi x hx => hi.2 x (hi.1 x hx)

omit [Fintype I] [DecidableEq I] in
lemma Equation.restrict (h : Equation E H g V w) (hd : D ≤ H) : Equation E D g V w :=
  Eventually.mono h fun i hi x hx s hs => hi x hx s (hd i hs)

omit [Fintype I] [DecidableEq I] in
lemma SameKey.shrink (hh : SameKey E g h a b) (hf : Refines F E) : SameKey F g h a b :=
  (Eventually.and hf hh).mono fun _ hi x hx => hi.2 x (hi.1 x hx)

omit [Fintype I] [DecidableEq I] in
lemma SameKey.flip (hk : SameKey E g h a b) : SameKey E h g b a := by
  filter_upwards [hk] with i hi x hx
  rw [add_comm,hi x hx,add_comm]

omit [Fintype I] [DecidableEq I] in
lemma SameKey.transfer (hk : SameKey E g h a b) {a' b' : Label X I}
    (ha : Agrees E a a') (hb : Agrees E b b') : SameKey E g h a' b' := by
  filter_upwards [hk,ha,hb] with i hi ha hb x hx
  rw [hi x hx,ha x hx,hb x hx]

omit [Fintype I] [DecidableEq I] in
lemma Blocks.shrink (hv : Blocks E V w) (hf : Refines F E) : Blocks F V w :=
  ⟨hv.nonempty,hv.disjoint,hv.coords,fun v h => (hv.supported v h).shrink hf⟩

lemma Piece.shrink (hg : Piece E V w e g) (hf : Refines F E) : Piece F V w e g := by
  obtain ⟨H,hH,h⟩ := hg.stored
  exact ⟨hg.valid.shrink hf,hg.coords,fun j hj => (hg.essential j hj).shrink hf,
    hg.aligned,H,hH,h.shrink hf⟩

lemma Piece.unique (hg : Piece E V w e g) (hh : Piece E V w e h) (he : Large E) :
    ∃ F, Large F ∧ Refines F E ∧ Agrees F g h := by
  obtain ⟨H,hH,h₁⟩ := hg.stored
  obtain ⟨D,hD,h₂⟩ := hh.stored
  refine hg.valid.equal hh.valid he (hH.inf hD) ?_
  filter_upwards [h₁,h₂] with i h₁ h₂ x hx s hs
  exact (h₁ x hx s hs.1).trans (h₂ x hx s hs.2).symm

omit [Fintype I] in
@[simp] lemma mem_parts {v : Finset I} : v ∈ parts V e ↔ v ∈ V ∧ v ⊆ e := mem_filter

omit [Fintype I] in
lemma Blocks.parts_disjoint (hv : Blocks E V w) (hd : Disjoint e f) :
    Disjoint (parts V e) (parts V f) := by
  refine disjoint_left.mpr fun v he hf => ?_
  obtain ⟨j,hj⟩ := hv.nonempty v (mem_parts.mp he).1
  exact disjoint_left.mp hd ((mem_parts.mp he).2 hj) ((mem_parts.mp hf).2 hj)

omit [Fintype I] in
lemma Aligned.parts_union (he : Aligned V e) (f : Finset I) :
    parts V (e ∪ f) = parts V e ∪ parts V f := by
  ext v
  simp only [mem_parts,mem_union]
  constructor
  · rintro ⟨hv,h⟩
    rcases he v hv with hv'|hv'
    · exact .inl ⟨hv,hv'⟩
    exact .inr ⟨hv,fun j hj => (mem_union.mp (h hj)).resolve_left (disjoint_left.mp hv' hj)⟩
  rintro (⟨hv,h⟩|⟨hv,h⟩)
  · exact ⟨hv,h.trans subset_union_left⟩
  exact ⟨hv,h.trans subset_union_right⟩

end LogRank.GroupClosure
