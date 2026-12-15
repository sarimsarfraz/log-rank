module
public import LogRank.Fractional.Sparse.Continuation
public import LogRank.Fractional.Domain.Fill

/-!
# Correcting the exceptional products

On a nearly monochromatic support leaf, resolve a small-index cut
immediately if one exists. Otherwise complete the leaf outside the
exceptional cuts, then detect the low-rank errors using matching
relations. The rank of the completed function is local to this leaf.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Sparse
open Finset Margin
open scoped Classical

variable {G L H I : Type} [Group G] [Group L] [Group H] [Fintype L]
variable {C : Frame G L} {D : I → Frame G H} {J : Finset I}
variable {A B : Finset G} {f : G → Bool} {g : L → Bool} {n s r k : ℕ}

lemma correction (ht : J.card ≤ s) (hr : rankOn (productMatrix f) A B ≤ r)
    (hg : Protocol (fun x y => g (x*y)) n) (hk : (productMatrix g).rank ≤ k)
    (ha : ∀ z ∈ C.pull (productSet A B), z ∉ C.exceptions D J → g z = f (C.eval z))
    (hc : ∀ i ∈ C.cutters D J, ∀ w, Solves A B f (C.sub (C.kernel (D i)) w 1) n) :
    Solves A B f C (n + s * Matching.stepCost s (r+k)) := by
  intro S hs T ht' u v he
  let R := C.cutters D J
  let K (i : I) := C.kernel (D i)
  have hme (i : I) : ∃ w : L, i ∈ R → C.Meets (D i) w := by
    by_cases hi : i ∈ R
    · obtain ⟨w,hw⟩ := (mem_filter.mp hi).2.1
      exact ⟨w,fun _ => hw⟩
    exact ⟨1,fun h => (hi h).elim⟩
  choose w hw using hme
  let a (i : I) (x : G) := Cosets.key (K i) ((u x)⁻¹*w i)
  let b (i : I) (y : G) := Cosets.key (K i) (v y)
  have hsup : Matching.Supported (error f g u v) S T R a b := by
    intro x hx y hy hne
    have he' := he x hx y hy
    have hz : u x * v y ∈ C.pull (productSet A B) := by
      rw [Frame.mem_pull,he']
      exact mul_mem_productSet (hs hx) (ht' hy)
    have hz' : u x * v y ∈ C.exceptions D J := by
      by_contra hn
      apply hne
      rw [error_zero,ha _ hz hn,he']
    obtain ⟨i,hi,hm⟩ := Frame.exceptional hz'
    exact ⟨i,hi,((hw i hi).labels _ _).mp hm⟩
  have hR : R.card ≤ s := (card_filter_le _ _).trans ht
  have hM := (rank_error f g u v hs ht').trans (Nat.add_le_add hr hk)
  refine On.mono (Matching.search hsup hM hR (hg.precomp u v)
    (fun x _ y _ => (error_zero f g u v x y).mp) ?_)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hR) _)
  exact fun i hi q => on_match hs ht' he _ _ (hc i hi (w i)) q

def Budget (G : Type) [Group G] (k b : ℕ) : Prop :=
  ∀ {L : Type} [Group L] [Fintype L], Frame G L → ∀ g : L → Bool,
    (productMatrix g).rank ≤ k → Protocol (fun x y => g (x*y)) b

def leafCost (r s : ℕ) (α : ℝ) :=
  2 * Nat.clog 2 ⌈(s:ℝ)/tolerance r α⌉₊ + s * Matching.stepCost s (r+2*rankCap r α)

variable [Fintype G] {Ω : Finset G} {α : ℝ} {b : ℕ}

lemma leaf (hs : 1 ≤ s) (ht : J.card ≤ s) (hr : 1 ≤ r) (hrk : rankOn (productMatrix f) A B ≤ r)
    (ho : Ω.Nonempty) (ha : 0 < α) (ha' : α ≤ 1)
    (hm : Minority (C.pull (productSet A B)) (tolerance r α))
    (hw : ∀ z ∈ C.pull (productSet A B), z ∉ C.exceptions D J → C.Covered A B Ω α z)
    (hb : Budget G (2*rankCap r α) b) (hn : b ≤ n)
    (hc : ∀ i ∈ C.cutters D J, ∀ w, Solves A B f (C.sub (C.kernel (D i)) w 1) n) :
    Solves A B f C (n + leafCost r s α) := by
  by_cases he : ∀ i ∈ C.cutters D J, ⌈(s:ℝ)/tolerance r α⌉₊ < (C.kernel (D i)).index
  · have hex := Frame.few_exceptions hs ht (tolerance_pos r ha) he
    obtain ⟨g,hg,hk⟩ := Frame.fill f hr hrk ho ha ha' hm hex hw
    have hp := (hb C g hk).mono hn
    exact (correction ht hrk hp hk hg hc).mono
      (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  push Not at he
  obtain ⟨i,hi,hindex⟩ := he
  refine (split (C.kernel (D i)) 1 (hc i hi)).mono ?_
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hindex)).trans
    (Nat.le_add_right _ _)) _

end LogRank.Fractional.Sparse
