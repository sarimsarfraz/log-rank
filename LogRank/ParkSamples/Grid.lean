module
public import LogRank.ParkSamples.Two

/-! Three partitions of four independent observations into two pairs. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Grid

abbrev Four (G : Type) := (G × G) × (G × G)

def grid (p q r s : Law G) := (p.pair q).pair (r.pair s)

def pairSums (x : Four G) := (total x.1,total x.2)
def S (x : Four G) := total (pairSums x)
def A (x : Four G) := total x.1
def B (x : Four G) := x.1.1 + x.2.1
def C (x : Four G) := x.1.2 + x.2.1

variable (p q r s : Law G)

lemma known (μ : Law (Four G)) (X Y : Four G → G) (t u : Law G)
    (hs : ∀ x, X x + Y x = S x)
    (h : μ.push (fun x => (X x,Y x)) = t.pair u) : condH μ S X = inter t u := by
  have he : μ.push S = t ⊛ u := by
    rw [← pair_sum,← h,push_comp]
    exact congrArg μ.push (funext fun x => (hs x).symm)
  have hf : (μ.push fun x => (S x,X x)).H = (μ.push fun x => (X x,Y x)).H := by
    refine H_push_eq _ (fun x y => ?_)
    simp only [Prod.mk.injEq,← hs]
    exact ⟨fun a => ⟨a.2,add_left_cancel (a.2 ▸ a.1 : X y + Y x = X y + Y y)⟩,
      fun a => ⟨congrArg₂ (· + ·) a.1 a.2,a.1⟩⟩
  rw [chain,h,he,H_pair] at hf
  unfold inter
  linarith

lemma cond_A : condH (grid p q r s) S A = inter (p ⊛ q) (r ⊛ s) :=
  known _ A (fun x => total x.2) _ _ (fun _ => rfl) (by
    unfold A grid
    rw [push_pair]
    congr 1 <;> exact pair_sum _ _)

lemma cond_B : condH (grid p q r s) S B = inter (p ⊛ r) (q ⊛ s) := by
  refine known _ B (fun x => x.1.2 + x.2.2) _ _ ?_ ?_
  · intro x
    unfold B S pairSums total
    dsimp
    abel
  apply ext_E
  intro f
  simp only [grid,E_push,E_pair,B,E_conv]
  exact p.E_congr fun _ _ => E_comm q r _

lemma cond_C : condH (grid p q r s) S C = inter (q ⊛ r) (p ⊛ s) := by
  refine known _ C (fun x => x.1.1 + x.2.2) _ _ ?_ ?_
  · intro x
    unfold C S pairSums total
    dsimp
    abel
  apply ext_E
  intro f
  simp only [grid,E_push,E_pair,C,E_conv]
  rw [E_comm p q]
  exact q.E_congr fun _ _ => E_comm p r _

omit [Fintype G] in
lemma known_pair (x y : Four G) : pairSums x = pairSums y ↔ (S x,A x) = (S y,A y) := by
  simp only [S,A,pairSums,total,Prod.mk.injEq]
  constructor
  · exact fun a => ⟨congrArg₂ (· + ·) a.1 a.2,a.1⟩
  · rintro ⟨h,g⟩
    rw [g] at h
    exact ⟨g,add_left_cancel h⟩

end Grid

end LogRank.Park
