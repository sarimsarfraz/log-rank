module
public import LogRank.InverseProduct.Anchor
public import LogRank.MixedAnd.Spec

/-! Inner and outer applications of mixed AND evaluation over the same idempotent cube. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise

variable {S : Type} [Monoid S] [StarMul S] [IsInverse S] [Fintype S]


open MixedAnd

def bits (R : ℕ) := Nat.clog 2 (2+R)
def cover (R : ℕ) := 10^20 * bits R ^ 8
def overhead (R C : ℕ) := C + cover R * bits R + cover R * bits R
def pass (R C : ℕ) := 10^30 * (C+1) * bits R ^ 8

variable (f : S → Bool) {R C : ℕ}

def eval (d : Idem S) (u v : S → S) (Z : Finset (Idem S)) (x y : S) :=
  f (u x * (d ⊓ meet Z).val * v y)

/-- All slices are polynomials with the same support dictionary.
Here u and v may restrict or repeat input rows and columns. -/
theorem evaluate (hm : Mixed) (hr : (table f).rank ≤ R) (d : Idem S) (u v : S → S)
    (P Q : S → Finset (Idem S)) (C : ℕ)
    (hs : ∀ Z, Covered (labels f d) key Z (cover R) → Slice P Q (eval f d u v) C Z) :
    Protocol (fun x y => eval f d u v (P x ∩ Q y) x y) (pass R C) := by
  apply hm (labels f d) key (fun a x y => block f a (u x) (v y)) P Q (eval f d u v) R C
  · exact (label_count f d).trans hr
  · refine le_trans ?_ ((label_rank f d).trans hr)
    exact sum_le_sum fun a _ => Matrix.rank_submatrix_le (block f a) u v
  · exact fun Z x y _ _ => expansion f d Z (u x) (v y)
  exact hs

def rightSafe (d : Idem S) (y : S) := star (safe d (star y))

omit [Fintype S] in
lemma rightSafe_eq (d : Idem S) {y : S} (h : d ≤ dst y) : rightSafe d y = y := by
  rw [rightSafe,safe_eq d (by rwa [src_star]),star_star]

omit [Fintype S] in
lemma rightSafe_dst (d : Idem S) (y : S) : d ≤ dst (rightSafe d y) := by
  rw [rightSafe,dst_star]
  exact safe_src _ _

/-- The inner cube uses only labels below d. Every physical input
is made valid by local preprocessing, so all tests pass. -/
theorem inner (hm : Mixed) (hr : (table f).rank ≤ R) (hb : PointBudget f C)
    (d : Idem S) :
    ∃ G, Protocol G (pass R (overhead R C)) ∧
      ∀ x y, d ≤ src x → d ≤ dst y → G x y = f (x*d.val*y) := by
  let u : S → Finset (Idem S) := fun _ => univ
  have hs (Z : Finset (Idem S)) (hZ : Covered (labels f d) key Z (cover R)) :
      Slice u u (eval f d (safe d) (rightSafe d)) (overhead R C) Z := by
    obtain ⟨U,hU,hc,he⟩ := hZ
    have ht : d ⊓ meet Z ≤ join U := inf_le_right.trans (meet_mono he)
    obtain ⟨G,hG,h⟩ := anchor hr hb hU hc ht
    exact ⟨_,hG.precomp (safe d) (rightSafe d),
      fun x y _ _ => h _ _ (safe_src d x) (rightSafe_dst d y)⟩
  refine ⟨_,evaluate f hm hr d (safe d) (rightSafe d) u u (overhead R C) hs,?_⟩
  intro x y hx hy
  have he : d ≤ meet univ := key_iff.mp (subset_univ _)
  simp only [eval,u,inter_self,inf_eq_left.mpr he,safe_eq d hx,rightSafe_eq d hy]

/-- The outer probes select the meet of the two private idempotents. -/
theorem outer (hm : Mixed) (hr : (table f).rank ≤ R) (hb : PointBudget f C) :
    Protocol (fun x y => f (x*y)) (pass R (pass R (overhead R C))) := by
  let P := fun x : S => key (src x)
  let Q := fun y : S => key (dst y)
  have hs (Z : Finset (Idem S)) (_ : Covered (labels f ⊤) key Z (cover R)) :
      Slice P Q (eval f ⊤ id id) (pass R (overhead R C)) Z := by
    obtain ⟨G,hG,h⟩ := inner f hm hr hb (meet Z)
    refine ⟨G,hG,?_⟩
    intro x y hx hy
    have hx' : meet Z ≤ src x := (meet_mono hx).trans_eq (meet_key _)
    have hy' : meet Z ≤ dst y := (meet_mono hy).trans_eq (meet_key _)
    simpa only [eval,top_inf_eq,id_eq] using h x y hx' hy'
  simpa only [eval,P,Q,meet_inter,meet_key,top_inf_eq,id_eq,sandwich] using
    evaluate f hm hr ⊤ id id P Q _ hs

end LogRank.InverseProduct
