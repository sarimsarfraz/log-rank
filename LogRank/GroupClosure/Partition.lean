module
public import LogRank.GroupClosure.Copies

/-!
# Maximizing the number of vertices

Partition each essential row into nonempty vertices, carrying supported
labels whose normalized characters multiply to the row character on an
admissible subgroup. Maximize the number of vertices over all positive
refinements. No vertex can subsequently be split on another such event.
-/

@[expose] public section
noncomputable section
namespace LogRank.GroupClosure
open Filter Finset
open scoped Classical

variable {X : Model} {I : Type} [Fintype I] [DecidableEq I]

structure Layout (E : Event X I) (S : Finset (Finset I)) (g : Finset I → Label X I)
    (V : Finset (Finset I)) (w : Finset I → Label X I) : Prop where
  blocks : Blocks E V w
  inside : ∀ v ∈ V, ∃ e ∈ S, v ⊆ e
  covers : ∀ e ∈ S, ∀ j ∈ e, ∃ v ∈ V, j ∈ v
  aligned : ∀ e ∈ S, Aligned V e
  stored : ∀ e ∈ S, ∃ H, Admissible H ∧ Equation E H (g e) (parts V e) w

structure Division (V : Finset (Finset I)) (v u t : Finset I) : Prop where
  mem : v ∈ V
  cover : u ∪ t = v
  disjoint : Disjoint u t
  left : u.Nonempty
  right : t.Nonempty

def replace (V : Finset (Finset I)) (v u t : Finset I) := insert u (insert t (V.erase v))

def replacement (w : Finset I → Label X I) (u t : Finset I) (a b : Label X I) :
    Finset I → Label X I := fun r => if r = u then a else if r = t then b else w r

def Factor (E : Event X I) (H : Region X) (g a b : Label X I) : Prop :=
  ∀ᶠ i in U, ∀ x, E i x → ∀ s ∈ H i,
    X.theta i (g i x) s = X.theta i (a i x) s * X.theta i (b i x) s

def Indivisible (E : Event X I) (V : Finset (Finset I)) (w : Finset I → Label X I) : Prop :=
  ∀ F H v u t a b, Large F → Refines F E → Admissible H → Division V v u t →
    OnCoords a u → OnCoords b t → Supported F a → Supported F b →
    Factor F H (w v) a b → False

variable {E F : Event X I} {V S : Finset (Finset I)} {w g : Finset I → Label X I}
  {a b : Label X I} {e v u t : Finset I} {H D : Region X}

lemma Indivisible.shrink (h : Indivisible E V w) (hf : Refines F E) : Indivisible F V w :=
  fun F' H v u t a b hF' hr => h F' H v u t a b hF' (hr.trans hf)

omit [Fintype I] in
lemma Layout.shrink (h : Layout E S g V w) (hf : Refines F E) : Layout F S g V w := by
  refine ⟨h.blocks.shrink hf,h.inside,h.covers,h.aligned,fun e he => ?_⟩
  obtain ⟨H,hH,heq⟩ := h.stored e he
  exact ⟨H,hH,heq.shrink hf⟩

omit [Fintype I] [DecidableEq I] in
lemma not_subset_of_disjoint (hu : u.Nonempty) (h : Disjoint u t) : ¬ u ⊆ t := by
  obtain ⟨i,hi⟩ := hu
  exact fun hsub => disjoint_left.mp h hi (hsub hi)

namespace Division
omit [Fintype I]

lemma left_subset (h : Division V v u t) : u ⊆ v := by
  rw [← h.cover]
  exact subset_union_left

lemma right_subset (h : Division V v u t) : t ⊆ v := by
  rw [← h.cover]
  exact subset_union_right

lemma ne (h : Division V v u t) : u ≠ t :=
  fun he => not_subset_of_disjoint h.left h.disjoint he.subset

lemma left_fresh (h : Division V v u t) (hv : Blocks E V w) : u ∉ V.erase v := by
  intro hu
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  exact not_subset_of_disjoint h.left (hv.disjoint _ hu _ h.mem hne) h.left_subset

lemma right_fresh (h : Division V v u t) (hv : Blocks E V w) : t ∉ V.erase v := by
  intro ht
  obtain ⟨hne,ht⟩ := mem_erase.mp ht
  exact not_subset_of_disjoint h.right (hv.disjoint _ ht _ h.mem hne) h.right_subset

lemma grows (h : Division V v u t) (hv : Blocks E V w) :
    V.card < (replace V v u t).card := by
  have hu : u ∉ insert t (V.erase v) := by simp [h.ne,h.left_fresh hv]
  rw [replace,card_insert_of_notMem hu,card_insert_of_notMem (h.right_fresh hv),
    card_erase_add_one h.mem]
  exact Nat.lt_succ_self _

lemma aligned (h : Division V v u t) (he : Aligned V e) :
    Aligned (replace V v u t) e := by
  have hs (r : Finset I) (hr : r ⊆ v) : r ⊆ e ∨ Disjoint r e :=
    (he v h.mem).imp (fun h => hr.trans h) (disjoint_of_subset_left hr)
  intro r hr
  rcases mem_insert.mp hr with rfl|hr
  · exact hs _ h.left_subset
  rcases mem_insert.mp hr with rfl|hr
  · exact hs _ h.right_subset
  exact he r (mem_erase.mp hr).2

lemma mem_old (h : Division V v u t) (hv : Blocks E V w) {r : Finset I}
    (hr : r ∈ V.erase v) : replacement w u t a b r = w r := by
  have hru : r ≠ u := fun he => h.left_fresh hv (he ▸ hr)
  have hrt : r ≠ t := fun he => h.right_fresh hv (he ▸ hr)
  simp [replacement,hru,hrt]

lemma split_blocks (h : Division V v u t) (hv : Blocks E V w)
    (ha : OnCoords a u) (hb : OnCoords b t) (sa : Supported E a) (sb : Supported E b) :
    Blocks E (replace V v u t) (replacement w u t a b) := by
  have hold (r : Finset I) (hr : r ∈ V.erase v) : Disjoint v r ∧ r ∈ V :=
    ⟨hv.disjoint _ h.mem _ (mem_erase.mp hr).2 (mem_erase.mp hr).1.symm,(mem_erase.mp hr).2⟩
  constructor
  · intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact h.left
    rcases mem_insert.mp hr with rfl|hr
    · exact h.right
    exact hv.nonempty r (hold r hr).2
  · intro r hr s hs hne
    simp only [replace,mem_insert] at hr hs
    rcases hr with rfl|rfl|hr <;> rcases hs with rfl|rfl|hs
    · exact (hne rfl).elim
    · exact h.disjoint
    · exact disjoint_of_subset_left h.left_subset (hold _ hs).1
    · exact h.disjoint.symm
    · exact (hne rfl).elim
    · exact disjoint_of_subset_left h.right_subset (hold _ hs).1
    · exact disjoint_of_subset_right h.left_subset (hold _ hr).1.symm
    · exact disjoint_of_subset_right h.right_subset (hold _ hr).1.symm
    exact hv.disjoint _ (hold _ hr).2 _ (hold _ hs).2 hne
  · intro r hr
    simp only [replace,mem_insert] at hr
    rcases hr with rfl|rfl|hr
    · simpa only [replacement,ite_true] using ha
    · simpa only [replacement,ite_eq_right h.ne.symm,ite_true] using hb
    rw [h.mem_old hv hr]
    exact hv.coords _ (hold _ hr).2
  intro r hr
  simp only [replace,mem_insert] at hr
  rcases hr with rfl|rfl|hr
  · simpa only [replacement,ite_true] using sa
  · simpa only [replacement,ite_eq_right h.ne.symm,ite_true] using sb
  rw [h.mem_old hv hr]
  exact hv.supported _ (hold _ hr).2

lemma split_equation (h : Division V v u t) (hv : Blocks E V w) (he : Aligned V e)
    {r : Label X I} (hs : Equation E H r (parts V e) w) (hf : Factor E D (w v) a b) :
    Equation E (H ⊓ D) r (parts (replace V v u t) e) (replacement w u t a b) := by
  have hu : u ∉ insert t (V.erase v) := by simp [h.ne,h.left_fresh hv]
  filter_upwards [hs,hf] with i hs hf x hx s hs'
  rw [hs x hx s hs'.1,parts,prod_filter,parts,prod_filter,
    ← mul_prod_erase V _ h.mem,replace,prod_insert hu,prod_insert (h.right_fresh hv)]
  have hprod : (∏ z ∈ V.erase v, if z ⊆ e then X.theta i (w z i x) s else 1) =
      ∏ z ∈ V.erase v,
        if z ⊆ e then X.theta i (replacement w u t a b z i x) s else 1 :=
    prod_congr rfl fun z hz => by rw [h.mem_old hv hz]
  rw [hprod]
  rcases he v h.mem with hve | hve
  · simp only [hve,h.left_subset.trans hve,h.right_subset.trans hve,ite_true,hf x hx s hs'.2,
      replacement,ite_eq_right h.ne.symm,mul_assoc]
  simp only [ite_eq_right (not_subset_of_disjoint (hv.nonempty _ h.mem) hve),
    ite_eq_right (not_subset_of_disjoint h.left (disjoint_of_subset_left h.left_subset hve)),
    ite_eq_right (not_subset_of_disjoint h.right (disjoint_of_subset_left h.right_subset hve)),
    one_mul]

end Division

omit [Fintype I] in
lemma Layout.split (h : Layout E S g V w) (hd : Division V v u t) (hD : Admissible D)
    (ha : OnCoords a u) (hb : OnCoords b t) (sa : Supported E a) (sb : Supported E b)
    (hf : Factor E D (w v) a b) :
    Layout E S g (replace V v u t) (replacement w u t a b) := by
  refine ⟨hd.split_blocks h.blocks ha hb sa sb,?_,?_,
    fun e he => hd.aligned (h.aligned e he),?_⟩
  · intro r hr
    obtain ⟨e,he,hve⟩ := h.inside _ hd.mem
    simp only [replace,mem_insert] at hr
    rcases hr with rfl|rfl|hr
    · exact ⟨e,he,hd.left_subset.trans hve⟩
    · exact ⟨e,he,hd.right_subset.trans hve⟩
    exact h.inside _ (mem_erase.mp hr).2
  · intro e he j hj
    obtain ⟨r,hr,hjr⟩ := h.covers e he j hj
    by_cases hv : r = v
    · rw [hv,← hd.cover] at hjr
      rcases mem_union.mp hjr with hu | ht
      · exact ⟨u,mem_insert_self _ _,hu⟩
      exact ⟨t,mem_insert_of_mem (mem_insert_self _ _),ht⟩
    exact ⟨r,mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hv,hr⟩)),hjr⟩
  intro e he
  obtain ⟨H,hH,hs⟩ := h.stored _ he
  exact ⟨H ⊓ D,hH.inf hD,hd.split_equation h.blocks (h.aligned _ he) hs hf⟩

variable {k : ℕ}

lemma Seeds.start (h : Seeds E k S g) (hk : 0 < k) (hp : Positive E) : Layout E S g S g := by
  have hn : ∀ e ∈ S, e.Nonempty := fun e he => card_pos.mp ((h.card e he).symm ▸ hk)
  refine ⟨⟨hn,h.disjoint,h.coords,fun e he => (h.valid e he).supported hp⟩,
    fun e he => ⟨e,he,Subset.rfl⟩,fun e he j hj => ⟨e,he,hj⟩,?_,?_⟩
  · intro e he v hv
    by_cases hve : v = e
    · exact .inl hve.subset
    exact .inr (h.disjoint _ hv _ he hve)
  intro e he
  have hparts : parts S e = {e} := by
    ext v
    rw [mem_parts,mem_singleton]
    constructor
    · rintro ⟨hv,hve⟩
      exact by_contra fun hne => not_subset_of_disjoint (hn _ hv) (h.disjoint _ hv _ he hne) hve
    rintro rfl
    exact ⟨he,Subset.rfl⟩
  refine ⟨⊤,.top X,Eventually.of_forall fun i x hx s hs => ?_⟩
  rw [hparts,prod_singleton]

/-- Choose a layout with the largest possible number of vertices. A
future positive refinement preserves its maximality. -/
theorem maximize_layout (he : Large E) (hk : 0 < k) (hg : Seeds E k S g) :
    ∃ F V w, Large F ∧ Refines F E ∧ Layout F S g V w ∧ Indivisible F V w := by
  let T := univ.filter fun V : Finset (Finset I) =>
    ∃ F w, Large F ∧ Refines F E ∧ Layout F S g V w
  have hs : S ∈ T := by
    obtain ⟨F,hF,hf,hp⟩ := he.positive
    exact mem_filter.mpr ⟨mem_univ _,F,g,hF,hf,(hg.shrink hf).start hk hp⟩
  obtain ⟨V,hV,hmax⟩ := T.exists_max_image card ⟨_,hs⟩
  obtain ⟨F,w,hF,hf,h⟩ := (mem_filter.mp hV).2
  refine ⟨F,V,w,hF,hf,h,?_⟩
  intro F' D v u t a b hF' hr hD hd ha hb sa sb heq
  have hl := (h.shrink hr).split hd hD ha hb sa sb heq
  exact (hd.grows h.blocks).not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _,F',_,hF',hr.trans hf,hl⟩))

theorem maximize_partition (he : Large E) (hk : 0 < k) (hg : Seeds E k S g) :
    ∃ F V w, Large F ∧ Refines F E ∧ Blocks F V w ∧ Indivisible F V w ∧
      ∀ e ∈ S, Piece F V w e (g e) := by
  obtain ⟨F,V,w,hF,hf,hl,hi⟩ := maximize_layout he hk hg
  have hg' := hg.shrink hf
  exact ⟨F,V,w,hF,hf,hl.blocks,hi,fun e h =>
    ⟨hg'.valid e h,hg'.coords e h,hg'.essential e h,hl.aligned e h,hl.stored e h⟩⟩

end LogRank.GroupClosure
