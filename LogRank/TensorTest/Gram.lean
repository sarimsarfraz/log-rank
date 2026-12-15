module

public import LogRank.TensorTest.Kron

/-!
# Multiplicativity of Gram transport

We first use two independent indices, hence can extend the identity by
linearity in each argument. For a common index, spanning of the paired
source suffices to identify that extension uniquely. The targets need
not span.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

variable {S T I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {x : S → EuclideanSpace ℂ I} {y : S → EuclideanSpace ℂ J}
  {z : S → EuclideanSpace ℂ K} {w : S → EuclideanSpace ℂ L}

lemma GramEq.kron (h : GramEq x z) (k : GramEq y w) :
    GramEq (fun s => TensorTest.kron (x s) (y s)) (fun s => TensorTest.kron (z s) (w s)) := by
  intro s t
  rw [inner_kron, inner_kron, h s t, k s t]

lemma GramEq.kron_independent {u : T → EuclideanSpace ℂ J} {v : T → EuclideanSpace ℂ L}
    (h : GramEq x z) (k : GramEq u v) :
    GramEq (fun p : S × T => TensorTest.kron (x p.1) (u p.2))
      (fun p : S × T => TensorTest.kron (z p.1) (v p.2)) :=
  (h.comp Prod.fst).kron (k.comp Prod.snd)

lemma transport_kron_independent {u : T → EuclideanSpace ℂ J} {v : T → EuclideanSpace ℂ L}
    (hx : Spans x) (hu : Spans u) (h : GramEq x z) (k : GramEq u v)
    (a : EuclideanSpace ℂ I) (b : EuclideanSpace ℂ J) :
    transport (hx.kron_independent hu) (h.kron_independent k) (kron a b) =
      kron (transport hx h a) (transport hu k b) := by
  let F := transport (hx.kron_independent hu) (h.kron_independent k)
  have hs (s : S) : F (kron (x s) b) = kron (z s) (transport hu k b) := by
    refine hu.induction (p := fun b => F (kron (x s) b) = kron (z s) (transport hu k b))
      ?_ (by simp) ?_ ?_ b
    · intro t
      rw [transport_apply]
      exact transport_apply (hx.kron_independent hu) (h.kron_independent k) (s, t)
    · intro b b' hb hb'
      rw [kron_add_right, map_add, hb, hb', map_add, kron_add_right]
    intro c b hb
    rw [kron_smul_right, map_smul, hb, map_smul, kron_smul_right]
  refine hx.induction
    (p := fun a => F (kron a b) = kron (transport hx h a) (transport hu k b))
    ?_ (by simp) ?_ ?_ a
  · intro s
    rw [transport_apply]
    exact hs s
  · intro a a' ha ha'
    rw [kron_add_left, map_add, ha, ha', map_add, kron_add_left]
  intro c a ha
  rw [kron_smul_left, map_smul, ha, map_smul, kron_smul_left]

/-- Multiplicativity on all pure tensors, given a spanning paired
source family on the common index. -/
theorem transport_kron (hx : Spans x) (hy : Spans y)
    (hxy : Spans (fun s => kron (x s) (y s))) (h : GramEq x z) (k : GramEq y w)
    (a : EuclideanSpace ℂ I) (b : EuclideanSpace ℂ J) :
    transport hxy (h.kron k) (kron a b) = kron (transport hx h a) (transport hy k b) := by
  have he : transport (hx.kron_independent hy) (h.kron_independent k) =
      transport hxy (h.kron k) :=
    transport_unique _ _ (fun s => transport_apply (hx.kron_independent hy)
      (h.kron_independent k) (s, s))
  rw [← he]
  exact transport_kron_independent hx hy h k a b

end LogRank.TensorTest
