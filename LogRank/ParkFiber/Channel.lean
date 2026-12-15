module
public import LogRank.Marton.Submod
public import LogRank.DyadicNoise.Spec

/-! The output law and entropy of two additive channels with fixed total input. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Fiber
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Independent additive channels with signal levels adding to h. -/
def channel (Y : Law G) (h a : G) := (Y.shift a).pair (Y.shift (h-a))

def output (h : G) (t : G × G × G) := (t.1+t.2.1,h-t.1+t.2.2)

def obs (t : G × G × G) := (t.1+t.2.1,t.1+t.2.2)

theorem push_channel (X Y : Law G) (h : G) :
    X.bind (channel Y h) = (X.pair (Y.pair Y)).push (output h) := by
  apply ext_E
  intro f
  simp only [E_bind,channel,E_pair,E_shift,E_push,output]
  refine X.E_congr fun a _ => Y.E_congr fun b _ => Y.E_congr fun c _ => ?_
  rw [add_comm b a,add_comm c (h-a)]

theorem sum_channel (X Y : Law G) (h : G) :
    (X.bind (channel Y h)).push (fun t => t.1+t.2) = (Y ⊛ Y).shift h := by
  rw [bind_push]
  simp only [channel,shift_pair_sum,add_sub_cancel,bind_const]

theorem H_channel (Y : Law G) (h a : G) : (channel Y h a).H = Y.H + Y.H := by
  have he (z : G) : (Y.shift z).H = Y.H :=
    H_inj Y (fun _ _ h' => add_right_cancel h')
  rw [channel,H_pair,he,he]

omit [Fintype G] in
theorem inj (h : G) : Function.Injective (fun t => (output h t,t.1)) := by
  intro x y he
  obtain ⟨hp,hx⟩ := Prod.mk.inj he
  unfold output at hp
  rw [hx] at hp
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hp
  exact Prod.ext hx (Prod.ext (add_left_cancel h₁) (add_left_cancel h₂))

theorem channel_info (X Y : Law G) (h : G) :
    X.E (fun a => (channel Y h a).KL (X.bind (channel Y h))) =
      X.H - condH (X.pair (Y.pair Y)) (output h) Prod.fst := by
  rw [H_bind_gap,push_channel]
  simp only [H_channel,E_const]
  have hc := chain (X.pair (Y.pair Y)) (output h) Prod.fst
  rw [H_inj _ (inj h),H_pair,H_pair] at hc
  linarith

omit [Fintype G] in
theorem translate (hb : ∀ a : G, a+a=0) (h : G) (x y : G × G × G) :
    output h x = output h y ↔ obs x = obs y := by
  have hn (a : G) : -a = a := neg_eq_of_add_eq_zero_right (hb a)
  simp only [output,obs,Prod.mk.injEq,sub_eq_add_neg,hn,add_assoc,add_right_inj]

end LogRank.Park.Fiber
