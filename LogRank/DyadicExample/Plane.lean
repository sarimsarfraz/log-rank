module
public import LogRank.DyadicCND.Main
public import LogRank.ParkWalk.Doubling

/-! Four-point laws with a strict covariance sign retained by dyadic convolution. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Example
open Entropy Entropy.Law Finset Real
open scoped Classical
open Park

abbrev Plane := ZMod 2 × ZMod 2

def x : Plane := (1,0)
def y : Plane := (0,1)
def t : Plane := (1,1)

lemma binary : ∀ z : Plane, z+z=0 := by decide

lemma sum_plane (g : Plane → ℝ) : ∑ a, g a = g 0 + g x + g y + g t := by
  have he : (univ : Finset Plane) = {0,x,y,t} := by decide
  rw [he,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  ring

lemma E_plane (w : Law Plane) (f : Plane → ℝ) :
    w.E f = w 0*f 0 + w x*f x + w y*f y + w t*f t :=
  sum_plane _

lemma sub (a b : Plane) : a-b = a+b := by
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_right (binary b)]

lemma xt : x+t = y := by decide
lemma yt : y+t = x := by decide
lemma tx : t+x = y := by decide
lemma ty : t+y = x := by decide
lemma xy : x+y = t := by decide
lemma yx : y+x = t := by decide

def Shape (w : Law Plane) : Prop :=
  w x + w y < w 0 + w t ∧ w 0 * w t < w x * w y

lemma convShape {w : Law Plane} (hs : Shape w) : Shape (w ⊛ w) := by
  obtain ⟨h₁,h₂⟩ := hs
  let a := w 0
  let b := w x
  let c := w y
  let d := w t
  have he : (w ⊛ w) 0 + (w ⊛ w) t - ((w ⊛ w) x + (w ⊛ w) y) =
      (a+d-(b+c))^2 := by
    simp only [conv_apply,E_plane,sub,zero_add,add_zero,binary,tx,ty,xt,yt,xy,yx,a,b,c,d]
    ring
  have hf : (w ⊛ w) x * (w ⊛ w) y - (w ⊛ w) 0 * (w ⊛ w) t =
      2*(b*c-a*d)*(a^2+d^2-b^2-c^2) := by
    simp only [conv_apply,E_plane,sub,zero_add,add_zero,binary,tx,ty,xt,yt,xy,yx,a,b,c,d]
    ring
  have hp : 0 < a+d-(b+c) := sub_pos.mpr h₁
  have hg : 0 < b*c-a*d := sub_pos.mpr h₂
  have hn : 0 ≤ b+c := add_nonneg (w.nn _) (w.nn _)
  have hu : 0 < a^2+d^2-b^2-c^2 := by nlinarith only [hp,hg,hn]
  constructor
  · rw [← sub_pos,he]
    positivity
  · rw [← sub_pos,hf]
    positivity

end LogRank.Dyadic.Example
