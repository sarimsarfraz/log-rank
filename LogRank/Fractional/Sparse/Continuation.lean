module
public import LogRank.Fractional.Matching.Search
public import LogRank.Fractional.Sparse.Family

/-!
# Continuations after a coset split

At a transcript the inputs live on a public subrectangle of the
original domains. Each player has local group coordinates. Only the
product of these coordinates needs to agree with the original inputs
under the current frame.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Sparse
open Finset
open scoped Classical

variable {G L : Type} [Group G] [Group L] {C : Frame G L}
variable {A B S T : Finset G} {f : G → Bool} {n m : ℕ} {u v : G → L}

def Inputs (C : Frame G L) (S T : Finset G) (u v : G → L) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, C.eval (u x * v y) = x*y

def Solves (A B : Finset G) (f : G → Bool) (C : Frame G L) (n : ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ B, ∀ u v, Inputs C S T u v → On (fun x y => f (x*y)) S T n

lemma Solves.mono (h : Solves A B f C n) (hn : n ≤ m) : Solves A B f C m :=
  fun S hs T ht u v hi => (h S hs T ht u v hi).mono hn

lemma split [Fintype L] (K : Subgroup L) (z : L)
    (h : ∀ g, Solves A B f (C.sub K g z) n) :
    Solves A B f C (n + 2 * Nat.clog 2 K.index) := by
  intro S hs T ht u v he
  refine On.split_cosets K u v z (fun q r => ?_)
  refine h r.out _ ((filter_subset _ _).trans hs) _ ((filter_subset _ _).trans ht)
    (fun x => Cosets.coord K (u x*q.out)) (fun y => Cosets.coord K (v y*z⁻¹)) ?_
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  rw [C.eval_sub,← Cosets.factor K z (u x) (v y) q r hy' hx']
  exact he _ hx _ hy

lemma on_match (hs : S ⊆ A) (ht : T ⊆ B) (he : Inputs C S T u v)
    (K : Subgroup L) (w : L) (h : Solves A B f (C.sub K w 1) n) (q : L ⧸ K) :
    On (fun x y => f (x*y))
      (S.filter fun x => Cosets.key K ((u x)⁻¹*w) = q)
      (T.filter fun y => Cosets.key K (v y) = q) n := by
  refine h _ ((filter_subset _ _).trans hs) _ ((filter_subset _ _).trans ht)
    (fun x => (Cosets.coord K ((u x)⁻¹*w))⁻¹) (fun y => Cosets.coord K (v y)) ?_
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  rw [C.eval_sub,mul_one,← Frame.matched_factor K w (u x) (v y) hx' hy']
  exact he _ hx _ hy

variable [Fintype L] {g : L → Bool}

def error (f : G → Bool) (g : L → Bool) (u v : G → L) :=
  productMatrix f - (productMatrix g).submatrix u v

lemma rank_error (f : G → Bool) (g : L → Bool) (u v : G → L) (hs : S ⊆ A) (ht : T ⊆ B) :
    rankOn (error f g u v) S T ≤ rankOn (productMatrix f) A B + (productMatrix g).rank := by
  let M := (productMatrix f).submatrix (fun x : S => x.val) (fun y : T => y.val)
  let N := (productMatrix g).submatrix (fun x : S => u x.val) (fun y : T => v y.val)
  exact (rank_sub_bound M N).trans (Nat.add_le_add (rankOn_mono _ hs ht)
    ((productMatrix g).rank_submatrix_le _ _))

omit [Fintype L] in
lemma error_zero (f : G → Bool) (g : L → Bool) (u v : G → L) (x y : G) :
    error f g u v x y = 0 ↔ g (u x * v y) = f (x*y) := by
  change sign (f (x*y)) - sign (g (u x * v y)) = 0 ↔ _
  cases f (x*y) <;> cases g (u x * v y) <;> norm_num [sign]

end LogRank.Fractional.Sparse
