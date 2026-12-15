module
public import LogRank.MixedAnd.PrivateDegree.Compare

/-!
# Public certificates for a privately specified function

Whenever the baseline is wrong, restoring its values on the certificate
alone flips the output at the actual point. This charges a mistake
directly to block sensitivity at that point.
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset Fractional
open scoped Classical

variable {I X Y : Type} [Fintype I] {T : I → Type}
  {F : (∀ i, T i) → X → Y → Bool} {z a : ∀ i, T i} {J R : Finset I}
  {f : (∀ i, T i) → Bool} {b u C n : ℕ}

def Certificate (f : (∀ i, T i) → Bool) (z : ∀ i, T i) (R J : Finset I) :=
  ∀ t, change z t ⊆ R → Disjoint (change z t) J → f t = f z

lemma Certificate.mistake (h : Certificate f z R J) (ha : change z a ⊆ R) (hn : f a ≠ f z) :
    Sensitive f a J := by
  let t (i : I) := if i ∈ J then z i else a i
  have ht : change z t ⊆ R := by
    intro i hi
    by_cases he : i ∈ J
    · simp [t,he] at hi
    exact ha (by simpa [t,he] using hi)
  have hd : Disjoint (change z t) J := disjoint_left.mpr fun i hi he => by simp [t,he] at hi
  refine ⟨t,?_,fun he => hn (he.symm.trans (h t ht hd))⟩
  intro i hi
  by_contra he
  simp [t,he] at hi

/-- On the remaining positions there are fewer than n disjoint
sensitive blocks at the actual input. -/
def Budget (f : (∀ i, T i) → Bool) (a : ∀ i, T i) (R : Finset I) (n : ℕ) :=
  ∀ B, Packed f a R B → B.card < n

lemma Budget.positive (h : Budget f a R n) : 0 < n := by
  simpa using h ∅ ⟨by simp [Separated],by simp⟩

variable [DecidableEq I]

lemma Budget.step (h : Budget f a R n) (hj : J ⊆ R) (hc : Certificate f z R J)
    (ha : change z a ⊆ R) : Budget f a (R \ J) (if f a = f z then n else n-1) := by
  intro B hb
  have hb' : Packed f a R B :=
    ⟨hb.1,fun s hs => ⟨((hb.2 s hs).1.trans sdiff_subset),(hb.2 s hs).2⟩⟩
  split
  · exact h _ hb'
  next hn =>
    have hs := hc.mistake ha hn
    have hd (s) (hu : s ∈ B) : Disjoint J s :=
      disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp ((hb.2 s hu).1 hi')).2 hi
    have hj' : J ∉ B := by
      obtain ⟨i,hi⟩ := hs.nonempty
      exact fun he => disjoint_left.mp (hd _ he) hi hi
    have hsep : Separated id (insert J B) := by
      convert hb.1.add hd using 3
    have h' := h (insert J B) ⟨hsep,fun s hu => by
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hj,hs⟩
      exact hb'.2 s hu⟩
    rw [card_insert_of_notMem hj'] at h'
    omega

variable [∀ i, Fintype (T i)]

/-- A small subfamily suffices if it detects all changes avoiding any
given small set of coordinates. -/
def Reduced (F : (∀ i, T i) → X → Y → Bool) (b u : ℕ) :=
  ∀ z R, ∃ K ⊆ near z R b, K.card ≤ 2^u ∧
    ∀ x y (J : Finset I), J.card ≤ allowance b b →
      (∀ t ∈ K, F t x y ≠ F z x y → ¬Disjoint (change z t) J) →
      ∀ t ∈ near z R b, F t x y ≠ F z x y → ¬Disjoint (change z t) J

lemma all_tests (F : (∀ i, T i) → X → Y → Bool) (b : ℕ) :
    Reduced F b (explicitBits T b) :=
  fun z R => ⟨_,Subset.rfl,card_near z R b,fun _ _ _ _ h => h⟩

variable [Fintype X] [Fintype Y]

lemma reveal_certificate (hF : ∀ z, Protocol (F z) C)
    (hb : ∀ x y, BS (fun t => F t x y) b) (hr : Reduced F b u)
    (z : ∀ i, T i) (R : Finset I) :
    Reveals (fun x y J => J ⊆ R ∧ J.card ≤ allowance b b ∧
      Certificate (fun t => F t x y) z R J) univ univ (6*b^2*(u + 2*C + 2)^2) := by
  obtain ⟨K,hK,hk,ht⟩ := hr z R
  obtain ⟨g,hg,he⟩ := draw hF hb hK hk
  have hmap : ValueProtocol (fun x y => g x y ∩ R) (6*b^2*(u + 2*C + 2)^2) := by
    clear he
    generalize (6*b^2*(u + 2*C + 2)^2) = m at *
    induction hg with
    | leaf J n => exact .leaf (J ∩ R) n
    | alice q H n _ ih => exact .alice q (fun i x y => H i x y ∩ R) n ih
    | bob q H n _ ih => exact .bob q (fun i x y => H i x y ∩ R) n ih
  refine ⟨_,hmap,fun x hx y hy => ?_⟩
  obtain ⟨hc,hact⟩ := he x hx y hy
  refine ⟨inter_subset_right,(card_le_card inter_subset_left).trans hc,?_⟩
  intro t hs hd
  by_contra hn
  obtain ⟨v,hv,hsub,hv'⟩ := minimal (hb x y) hs hn
  refine ht x y _ hc (fun t ht hn => hact t ht ((minus_ne ..).mpr hn)) v hv hv' ?_
  exact disjoint_left.mpr fun i hi hi' =>
    disjoint_left.mp hd (hsub hi) (mem_inter.mpr ⟨hi',hs (hsub hi)⟩)

end LogRank.PrivateDegree
