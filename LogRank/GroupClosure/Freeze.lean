module
public import LogRank.GroupClosure.Partition

/-!
# Freezing the complement of a set of vertices

Resample the complement while retaining the original event with probability
at least its squared mass. Fix the new coordinates and intersect with
the kernels of all frozen block labels. This preserves the product identity
on the retained vertices, while the two new labels need only be supported.
-/

@[expose] public section
noncomputable section
namespace LogRank.GroupClosure
open Filter Finset Parent Fusion
open scoped Classical

variable {X : Model} {I : Type} [Fintype I] [DecidableEq I]
  {E F : Event X I} {V T L : Finset (Finset I)} {w : Finset I → Label X I}
  {a b g h : Label X I} {e f J K : Finset I} {H : Region X}

def fixed (g : Label X I) (J : Finset I) (y : ∀ i, Input X I i) : Label X I :=
  fun i x => g i (blend J x (y i))

omit [Fintype I] in
lemma OnCoords.fixed (hg : OnCoords g J) (K : Finset I) (y : ∀ i, Input X I i) :
    OnCoords (GroupClosure.fixed g K y) (J ∩ K) :=
  Eventually.mono hg fun i hi => Agreement.uses_inter hi K (y i)

lemma Large.freeze (he : Large E) (J : Finset I) :
    ∃ (y : ∀ i, Input X I i) (F : Event X I),
      Large F ∧ Refines F E ∧ ∀ᶠ i in U, ∀ x, F i x → E i (blend J x (y i)) := by
  obtain ⟨c,hc,_,hm⟩ := he
  let event (i) (y x : Input X I i) := E i x ∧ E i (blend J x y)
  have hb : ∀ᶠ i in U, ∃ y, c^2 ≤ mass (X.p i) (event i y) := by
    filter_upwards [hm] with i hi
    let m (y) := mass (X.p i) (event i y)
    obtain ⟨y,_,hy⟩ := univ.exists_max_image m univ_nonempty
    have hp : IsLaw (iid (I := I) (X.p i)) := law_iid (X.atIndex i).law
    refine ⟨y,?_⟩
    calc
      _ ≤ mass (X.p i) (E i) ^ 2 := pow_le_pow_left₀ hc.le hi 2
      _ ≤ avg (iid (X.p i)) m := Agreement.resample (X.atIndex i).law _ _
      _ ≤ avg (iid (I := I) (X.p i)) (fun _ => m y) :=
        avg_mono hp (fun z => hy z (mem_univ z))
      _ = _ := avg_const hp _
  obtain ⟨y,hy⟩ := late_choice hb
  exact ⟨y,fun i => event i (y i),large_of_bound (pow_pos hc _) hy,
    Eventually.of_forall (fun _ _ hx => hx.1),Eventually.of_forall (fun _ _ hx => hx.2)⟩

def PairEquation (E : Event X I) (H : Region X) (a b : Label X I)
    (T : Finset (Finset I)) (w : Finset I → Label X I) : Prop :=
  ∀ᶠ i in U, ∀ x, E i x → ∀ s ∈ H i,
    X.theta i (a i x) s * X.theta i (b i x) s = ∏ v ∈ T, X.theta i (w v i x) s

omit [Fintype I] [DecidableEq I] in
lemma PairEquation.flip (h : PairEquation E H a b T w) : PairEquation E H b a T w := by
  filter_upwards [h] with i hi x hx s hs
  rw [mul_comm,hi x hx s hs]

omit [Fintype I] [DecidableEq I] in
lemma PairEquation.shrink (h : PairEquation E H a b T w) (hf : Refines F E) :
    PairEquation F H a b T w :=
  (Eventually.and hf h).mono fun _ hi x hx => hi.2 x (hi.1 x hx)

lemma Piece.combine (hg : Piece E V w e g) (hh : Piece E V w f h)
    (hv : Blocks E V w) (hd : Disjoint e f) (hs : SameKey E g h a b) :
    ∃ H, Admissible H ∧ PairEquation E H a b (parts V (e ∪ f)) w := by
  obtain ⟨H,hH,heq⟩ := hg.stored
  obtain ⟨D,hD,hfe⟩ := hh.stored
  refine ⟨H ⊓ D,hH.inf hD,?_⟩
  filter_upwards [heq,hfe,hs] with i heq hfe hs x hx s ht
  rw [hg.aligned.parts_union f,prod_union (hv.parts_disjoint hd),← heq x hx s ht.1,
    ← hfe x hx s ht.2]
  exact (X.P i).theta_pair (hs x hx).symm s

/-- Freeze all but the coordinates in J. Every vertex outside L has a
fixed, supported label at the blended input, so its normalized character
can be made identically one by a further admissible restriction. -/
theorem PairEquation.freeze (h : PairEquation E H a b T w) (he : Large E)
    (hH : Admissible H) (hv : Blocks E V w) (ht : T ⊆ V)
    (sa : Supported E a) (sb : Supported E b)
    (hl : L ⊆ T) (hin : ∀ v ∈ L, v ⊆ J) (hout : ∀ v ∈ T \ L, Disjoint v J) :
    ∃ (F : Event X I) (y : ∀ i, Input X I i) (D : Region X),
      Large F ∧ Refines F E ∧ Admissible D ∧ Supported F (fixed a J y) ∧
        Supported F (fixed b J y) ∧ PairEquation F D (fixed a J y) (fixed b J y) L w := by
  obtain ⟨y,F,hF,hf,hy⟩ := he.freeze J
  have hc : ∀ᶠ i in U, ∀ v ∈ T, Uses v (w v i) :=
    (eventually_all_finset T).mpr fun v h => hv.coords v (ht h)
  have ha : ∀ v ∈ T \ L, ∀ᶠ i in U, w v i (y i) ∈ (X.atIndex i).S := by
    intro v hvl
    have hvt := (mem_sdiff.mp hvl).1
    filter_upwards [hc,hv.supported _ (ht hvt),hy,hF.eventually_exists] with i hc hs hy he
    obtain ⟨x,hx⟩ := he
    rw [← blend_preserves_right (hc v hvt) (hout v hvl).symm x]
    exact hs _ (hy x hx)
  obtain ⟨D,hD,hd⟩ := Admissible.kill (T \ L) (fun v i => w v i (y i)) ha
  refine ⟨F,y,H ⊓ D,hF,hf,hH.inf hD,?_,?_,?_⟩
  · exact (Eventually.and hy sa).mono fun _ hi x hx => hi.2 _ (hi.1 x hx)
  · exact (Eventually.and hy sb).mono fun _ hi x hx => hi.2 _ (hi.1 x hx)
  filter_upwards [h,hy,hc] with i h hy hc x hx s hs
  unfold fixed
  rw [h _ (hy x hx) s hs.1]
  have hone (v) (hvt : v ∈ T) (hn : v ∉ L) :
      X.theta i (w v i (blend J x (y i))) s = 1 := by
    have hvl := mem_sdiff.mpr ⟨hvt,hn⟩
    rw [blend_preserves_right (hc v hvt) (hout v hvl).symm x]
    exact (X.P i).theta_ker (hd i v hvl hs.2)
  rw [← prod_subset hl hone]
  refine prod_congr rfl fun v hv => ?_
  have hu : Uses J (w v i) := fun x z heq =>
    hc _ (hl hv) x z fun j hj => heq j (hin _ hv hj)
  rw [blend_preserves_left hu]

end LogRank.GroupClosure
