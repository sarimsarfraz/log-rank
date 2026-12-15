module
public import LogRank.TangentFock.Index

/-! Monomials in old and new indeterminates. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

namespace Mono

def keep (U : Type) [Fintype U] (x : Mono W n) : Mono (W ⊕ U) n :=
  ⟨Sum.elim x.val (fun _ => 0), by simpa [Fintype.sum_sum_type] using x.le⟩

def mark (u : U) (x : Mono W n) (h : x.deg < n) : Mono (W ⊕ U) n :=
  ⟨Sum.elim x.val (fun v => if u = v then 1 else 0), by
    simpa [Fintype.sum_sum_type,deg] using h⟩

lemma keep_inj (U : Type) [Fintype U] :
    Function.Injective (keep (W := W) (n := n) U) := by
  intro x y h
  exact Mono.ext (funext fun w => congrArg (fun z => z.val (.inl w)) h)

lemma mark_inj {x y : Mono W n} {u v : U} {hx : x.deg < n} {hy : y.deg < n}
    (h : mark u x hx = mark v y hy) : u = v ∧ x = y := by
  refine ⟨?_,Mono.ext (funext fun w => congrArg (fun z => z.val (.inl w)) h)⟩
  simpa [mark] using congrArg (fun z => z.val (.inr v)) h

lemma mark_ne (x : Mono W n) (u : U) (y : Mono W n) (h : y.deg < n) :
    mark u y h ≠ keep U x := by
  intro he
  have e := congrArg (fun z => z.val (.inr u)) he
  simp [mark,keep] at e

@[simp] lemma deg_keep (U : Type) [Fintype U] (x : Mono W n) :
    (keep U x).deg = x.deg := by simp [deg,keep,Fintype.sum_sum_type]

@[simp] lemma deg_mark (u : U) (x : Mono W n) (h : x.deg < n) :
    (mark u x h).deg = x.deg + 1 := by simp [deg,mark,Fintype.sum_sum_type]

@[simp] lemma weight_keep (U : Type) [Fintype U] (x : Mono W n) :
    (keep U x).weight = x.weight := by simp [weight,keep,Fintype.prod_sum_type]

@[simp] lemma weight_mark (u : U) (x : Mono W n) (h : x.deg < n) :
    (mark u x h).weight = x.weight := by
  have he : ∀ v : U, (if u = v then 1 else 0 : ℕ).factorial = 1 := by
    intro v
    split <;> simp
  simp [weight,mark,Fintype.prod_sum_type,he]

lemma times_keep (U : Type) [Fintype U] (x : Mono W a) (y : Mono W b) :
    (keep U x).times (keep U y) = keep U (x.times y) := by
  ext w
  cases w <;> rfl

lemma times_left (u : U) (x : Mono W a) (y : Mono W b)
    (hx : x.deg < a) (h : (x.times y).deg < a+b) :
    (mark u x hx).times (keep U y) = mark u (x.times y) h := by
  ext w
  cases w <;> rfl

lemma times_right (u : U) (x : Mono W a) (y : Mono W b)
    (hy : y.deg < b) (h : (x.times y).deg < a+b) :
    (keep U x).times (mark u y hy) = mark u (x.times y) h := by
  ext w
  cases w <;> simp [mark,keep,times]

lemma times_ne (u v : U) (x : Mono W a) (y : Mono W b)
    (hx : x.deg < a) (hy : y.deg < b) (z : Mono W (a+b)) :
    (mark u x hx).times (mark v y hy) ≠ keep U z := by
  intro he
  have e := congrArg (fun t => t.val (.inr u)) he
  simp [mark,keep,times] at e

end Mono

end LogRank.TangentFock
