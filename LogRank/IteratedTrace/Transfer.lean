module
public import LogRank.IteratedTrace.Reduction

/-! From the local rank tradeoff to communication on a full sign matrix. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}

def signs (M : X → Y → Bool) (x : X) (y : Y) := sign (M x y)

theorem Finish.zero (F : X → Y → ℝ) : Finish F 0 0 := by
  intro S T hr
  have h : Fractional.rankOn (Matrix.of F) S T = 0 := Nat.eq_zero_of_le_zero hr
  obtain ⟨B,_,hb,hs⟩ := Fractional.basis_exists (Matrix.of F) S T
  rw [h,card_eq_zero] at hb
  refine ⟨_,.leaf (fun _ => 0) _,fun x hx y hy => ?_⟩
  obtain ⟨g,hg⟩ := hs x hx
  symm
  simpa only [hb,sum_empty,Matrix.of_apply] using hg y hy

lemma local_output {M : X → Y → Bool} (hp : Protocol M c) : BobProtocol M c := by
  induction hp with
  | leaf b n => exact .leaf (fun _ => b) _
  | alice q F n _ ih => exact .alice q F n ih
  | bob q F n _ ih => exact .bob q F n ih

theorem UpTo.finish (hb : UpTo r c) (M : X → Y → Bool) : Finish (signs M) r c := by
  intro S T hr
  by_cases hs : S.Nonempty
  swap
  · exact ⟨_,.leaf (fun _ => 0) _,fun x hx => (hs ⟨x,hx⟩).elim⟩
  by_cases ht : T.Nonempty
  swap
  · exact ⟨_,.leaf (fun _ => 0) _,fun _ _ y hy => (ht ⟨y,hy⟩).elim⟩
  let u (x : X) : S := if h : x ∈ S then ⟨x,h⟩ else ⟨_,hs.choose_spec⟩
  let v (y : Y) : T := if h : y ∈ T then ⟨y,h⟩ else ⟨_,ht.choose_spec⟩
  have hP := local_output (hb (fun (x : S) (y : T) => M x.val y.val) hr)
  refine ⟨_,(hP.precomp u v).map (fun b _ => sign b),fun x hx y hy => ?_⟩
  simp [u,v,hx,hy,signs]

theorem announce {M : X → Y → Bool} (hp : BobProtocol (signs M) c) : Protocol M (c+1) := by
  have hh := (hp.map fun z _ => decide (z = 1)).announce
  have he : (fun x y => decide (signs M x y = 1)) = M := by
    funext x y
    cases h : M x y <;> norm_num [signs,h,sign]
  rwa [he] at hh

variable [Fintype X] [Fintype Y] [Fintype I] [NeZero k] {M : X → Y → Bool}

theorem tradeoff (hp : ∀ y, Play D k (column (signs M) y) h univ V) (hd : finrank ℝ V ≤ d)
    (hf : Finish (signs M) r c) (hq : 1 ≤ q) (hm : 2 ≤ k*q) (hr : d < q^h*(r+1)) :
    Protocol M (cost k (Fintype.card I) q d h c + 1) := by
  have h : Ready D k (signs M) h univ univ V := fun y _ => hp y
  exact announce (reduction h ((dim_le _ _).trans hd) hf hq hm hr).univ

theorem through_rank (hp : ∀ y, Play D k (column (signs M) y) h univ V)
    (hd : finrank ℝ V ≤ d) (hb : UpTo (d/q^h) c)
    (hq : 1 ≤ q) (hm : 2 ≤ k*q) :
    Protocol M (cost k (Fintype.card I) q d h c + 1) :=
  tradeoff hp hd (hb.finish M) hq hm (by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (pow_pos hq h)).mp (Nat.lt_succ_self _))

theorem logarithmic (hp : ∀ y, Play D k (column (signs M) y) h univ V)
    (hd : finrank ℝ V ≤ d) (hh : d < 2^h) :
    Protocol M (cost k (Fintype.card I) 2 d h 0 + 1) :=
  tradeoff hp hd (Finish.zero _) (by decide) (by have := NeZero.pos k; omega) (by simpa)

end LogRank.IteratedTrace
