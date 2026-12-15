module
public import LogRank.MixedAnd.Catalog
public import LogRank.MixedAnd.Messages
public import LogRank.MixedAnd.Witness

/-!
# Paths that survive public deletion

A valid history has a list of witness rectangles with a common
input pair among the survivors. The number of rounds used for this
test decreases by one when a witness is added. Both strips at the
next earlier round therefore have more than three quarters of the
original mass. Their intersection has more than half.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset MixedSampling
open scoped Classical

variable {I X Y A : Type} [DecidableEq I] {G : Game I X Y A}

def row (J : List (Rect X Y)) (x : X) := ∀ w ∈ J, x ∈ w.1
def col (J : List (Rect X Y)) (y : Y) := ∀ w ∈ J, y ∈ w.2

namespace Node
variable (N : Node G) {W : Finset (Rect X Y)} {d : ℕ}

def bigL (U : Finset X) := 3*N.L < 4*N.mass U N.V
def bigR (V : Finset Y) := 3*N.L < 4*N.mass N.U V

def rows (W : Finset (Rect X Y)) (d r : ℕ) := remain N.U (words W (t d)) row N.bigL r
def cols (W : Finset (Rect X Y)) (d r : ℕ) := remain N.V (words W (t d)) col N.bigR r

def Good (W : Finset (Rect X Y)) (d : ℕ) (L : List (Finset I)) : Prop :=
  ∃ J : List (Rect X Y), J.length = L.length ∧ (∀ w ∈ J, w ∈ W) ∧
    (∃ x ∈ N.rows W d (t d - L.length), row J x) ∧
    (∃ y ∈ N.cols W d (t d - L.length), col J y) ∧
    ∀ x y, row J x → col J y → ∀ s ∈ L, N.changed s x y

lemma good_nil (hr : (N.rows W d (t d)).Nonempty) (hc : (N.cols W d (t d)).Nonempty) :
    N.Good W d [] := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := hc
  exact ⟨[],rfl,by simp,⟨x,hx,by simp [row]⟩,⟨y,hy,by simp [col]⟩,by simp⟩

lemma good_step (hw : N.Witnesses W) (L : List (Finset I)) (hg : N.Good W d L)
    (hl : L.length < t d) :
    ∃ U ⊆ N.U, ∃ V ⊆ N.V, N.L < 2 * N.mass U V ∧
      ∀ u ∈ N.S, 0 < N.w U V u → ∃ s ∈ N.S, s ⊆ u ∧ N.Good W d (s :: L) := by
  obtain ⟨J,hj,hJ,⟨x,hx,hx'⟩,⟨y,hy,hy'⟩,h⟩ := hg
  let r := t d - (L.length + 1)
  let E := words W (t d)
  let U := cut row (N.rows W d r) J
  let V := cut col (N.cols W d r) J
  have hu : U ⊆ N.U := cut_le E row N.bigL _ _
  have hv : V ⊆ N.V := cut_le E col N.bigR _ _
  refine ⟨U,hu,V,hv,?_,?_⟩
  · have he : J ∈ E := mem_words hJ (by omega)
    have hr : t d - L.length = r+1 := by unfold r; omega
    rw [hr] at hx hy
    have h₁ : 3*N.L < 4*N.mass U N.V := survive E row N.bigL hx he hx'
    have h₂ : 3*N.L < 4*N.mass N.U V := survive E col N.bigR hy he hy'
    have h₃ := N.strips hu hv
    omega
  intro u hs hn
  obtain ⟨s,hS,hsu,w,hW,hc,x,hx,y,hy,hxy⟩ := N.witness_of_weight hw hu hv hs hn
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  refine ⟨s,hS,hsu,w :: J,by simp [hj],?_,⟨x,hx,?_⟩,⟨y,hy,?_⟩,?_⟩
  · simpa only [List.forall_mem_cons] using And.intro hW hJ
  · simpa only [row,List.forall_mem_cons] using And.intro hxy.1 hx'
  · simpa only [col,List.forall_mem_cons] using And.intro hxy.2 hy'
  intro x y hr hc'
  simp only [row,col,List.forall_mem_cons] at hr hc'
  exact List.forall_mem_cons.mpr ⟨hc x y ⟨hr.1,hc'.1⟩,h x y hr.2 hc'.2⟩

lemma extend (hw : N.Witnesses W) (hs : N.Smooth d)
    (L : List (Finset I)) (hg : N.Good W d L) (hl : L.length < t d) :
    ∃ (B : Finset (Finset I)) (w : Finset I → ℕ) (a : Finset I → Finset I),
      0 < ∑ u ∈ B, w u ∧
      (∀ u ∈ B, a u ∈ N.S ∧ a u ⊆ u ∧ N.Good W d (a u :: L)) ∧
      (∀ D, Difference N.S (t d) D → M d * (∑ u ∈ B with D ⊆ u, w u) ≤ ∑ u ∈ B, w u) := by
  obtain ⟨U,hu,V,hv,hm,he⟩ := N.good_step hw L hg hl
  let B := N.S.filter fun u => 0 < N.w U V u
  have hb (u) (h : u ∈ B) := he u (mem_filter.mp h).1 (mem_filter.mp h).2
  choose! a ha using hb
  have hsum : (∑ u ∈ B, N.w U V u) = N.mass U V :=
    sum_filter_of_ne fun _ _ h => Nat.pos_of_ne_zero h
  refine ⟨B,N.w U V,a,by rw [hsum]; omega,ha,?_⟩
  intro D hd
  have ht : (∑ u ∈ B with D ⊆ u, N.w U V u) ≤ N.freq D := by
    refine (sum_le_sum fun s _ => N.w_mono hu hv s).trans ?_
    exact sum_le_sum_of_subset (filter_subset_filter _ (filter_subset ..))
  have hc := (Nat.mul_le_mul_left (2 * M d) ht).trans (hs D hd)
  rw [Nat.mul_assoc] at hc
  rw [hsum]
  omega

/-- Convert the sign polynomial to a zero-one polynomial at the
realized pair. Only the down-set below the observed union is needed. -/
lemma realized (L : List (Finset I)) (hg : N.Good W d L) (_ : L.length = t d) :
    ∃ (c : Finset I → ℝ) (b : ℝ),
      (∀ Z ⊆ L.toFinset.biUnion id, value N.S c b Z = 0 ∨ value N.S c b Z = 1) ∧
      (∀ s ∈ L, value N.S c b s ≠ value N.S c b ∅) := by
  obtain ⟨J,_,_,⟨x,hx,hr⟩,⟨y,hy,hc⟩,hh⟩ := hg
  have hu : x ∈ N.U := remain_le _ _ _ _ hx
  have hv : y ∈ N.V := remain_le _ _ _ _ hy
  have hd := hh x y hr hc
  let c := fun s => N.H s x y / 2
  let b := (sign (G.F N.Z x y) + 1) / 2
  have he (Z) (hp : Z ⊆ G.P x) (hq : Z ⊆ G.Q y) :
      value N.S c b Z = (sign (G.F (N.Z ∪ Z) x y) + 1) / 2 := by
    unfold value c b
    rw [← sum_div,N.eval x hu y hv Z hp hq]
    ring
  refine ⟨c,b,?_,?_⟩
  · intro Z hz
    have hp : Z ⊆ G.P x := hz.trans (biUnion_subset_iff_forall_subset.mpr fun s hs =>
      (hd s (List.mem_toFinset.mp hs)).1)
    have hq : Z ⊆ G.Q y := hz.trans (biUnion_subset_iff_forall_subset.mpr fun s hs =>
      (hd s (List.mem_toFinset.mp hs)).2.1)
    rw [he _ hp hq]
    cases G.F (N.Z ∪ Z) x y <;> norm_num [sign]
  intro s hs
  obtain ⟨hp,hq,hn⟩ := hd s hs
  rw [he _ hp hq,he _ (empty_subset _) (empty_subset _),union_empty]
  cases e : G.F (N.Z ∪ s) x y <;> cases e' : G.F N.Z x y <;>
    first | exact (hn (e.trans e'.symm)).elim | norm_num [sign]

end Node
end LogRank.MixedAnd
