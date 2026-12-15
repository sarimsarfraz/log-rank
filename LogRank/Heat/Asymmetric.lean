module
public import LogRank.Heat.Information
public import LogRank.Heat.FineGrid

/-!
# Asymmetric observations

Observe the two labels at different noise times and retain only the
first observation in the information bound. Summing the observations
still detects their known total at the sum of the two times.
-/

@[expose] public section
noncomputable section
namespace LogRank
open Finset Real
open scoped Classical

namespace Entropy.Law
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  (p : Law A) (q : Law B)

/-- Product of two independent laws. -/
def pair : Law (A × B) := p.joint (fun _ => q)

theorem pair_apply (x : A × B) : p.pair q x = p x.1 * q x.2 := rfl

theorem E_pair (f : A × B → ℝ) : (p.pair q).E f = p.E (fun x => q.E (fun y => f (x,y))) :=
  p.E_joint _ _

@[simp] theorem pair_fst : (p.pair q).push Prod.fst = p := by
  apply ext_E
  intro f
  simp [E_push,E_pair]

@[simp] theorem pair_snd : (p.pair q).push Prod.snd = q := by
  apply ext_E
  intro f
  simp [E_push,E_pair]

theorem bind_push (K : A → Law B) (f : B → C) :
    (p.bind K).push f = p.bind (fun x => (K x).push f) := by
  apply ext_E
  intro g
  simp only [E_push,E_bind]

theorem KL_pair {u : Law A} {v : Law B} (hp : p.AC u) (hq : q.AC v) :
    (p.pair q).KL (u.pair v) = p.KL u + q.KL v := by
  rw [KL,E_pair]
  have h (x y) (hx : 0 < p x) (hy : 0 < q y) :
      log (p.pair q (x,y)) - log (u.pair v (x,y)) =
        log (p x) - log (u x) + (log (q y) - log (v y)) := by
    rw [pair_apply,pair_apply,log_mul hx.ne' hy.ne',log_mul (hp _ hx).ne' (hq _ hy).ne']
    ring
  refine (p.E_congr (g := fun x => q.E (fun y =>
    log (p x) - log (u x) + (log (q y) - log (v y))))
    (fun x hx => q.E_congr fun y hy => h _ _ hx hy)).trans ?_
  simp only [E_add,E_sub,E_const,KL]

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem shift_pair_sum (u v : Law G) (a b : G) :
    ((u.shift a).pair (v.shift b)).push (fun x => x.1+x.2) = (u ⊛ v).shift (a+b) := by
  apply ext_E
  intro f
  rw [E_push,E_pair,E_shift,E_shift,E_conv]
  refine u.E_congr fun x _ => ?_
  rw [E_shift]
  exact v.E_congr fun y _ => congrArg f (by dsimp only; abel)

theorem pair_sum (u v : Law G) :
    (u.pair v).push (fun x => x.1+x.2) = u ⊛ v := by
  apply ext_E
  intro f
  rw [E_push,E_pair,E_conv]

end Entropy.Law

namespace Heat
open Entropy Entropy.Law
variable {Ω B : Type} [Fintype Ω] (μ : Law Ω) (F : Ω → B)

theorem info_push {A C : Type} [Fintype A] [Fintype C] (K : Ω → Law A) (f : A → C) :
    info μ F (fun x => (K x).push f) ≤ info μ F K := by
  refine μ.E_mono fun x hx => ?_
  rw [← bind_push]
  exact KL_push_le (ac_bind _ K (posterior_self μ F hx)) _

namespace Kernel
variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G} (W : Kernel η)
    (A B' : Ω → G)

/-- Asymmetric information estimate, equation (10) of the
stretched-exponential argument. -/
theorem asymmetric {t u : ℕ} (ht : 1 ≤ t) (hu : 1 ≤ u)
    (h : ∀ x y, 0 < μ x → 0 < μ y → F x = F y → A x + B' x = A y + B' y) :
    info μ F (fun x => (W.p t).shift (A x)) ≤
      μ.E (fun x => W.D t (A x) + W.D u (B' x) - W.D (t+u) (A x + B' x)) := by
  let L := fun x => ((W.p t).shift (A x)).pair ((W.p u).shift (B' x))
  let r := (W.p t).pair (W.p u)
  have hk : info μ F (fun x => (W.p t).shift (A x)) ≤ info μ F L := by
    simpa only [L,pair_fst] using info_push μ F L Prod.fst
  have hr (x) (hx : 0 < μ x) :
      W.D (t+u) (A x + B' x) ≤ ((posterior μ F x).bind L).KL r := by
    let s := fun y : G × G => y.1 + y.2
    have hl : ((posterior μ F x).bind L).push s =
        (W.p (t+u)).shift (A x + B' x) := by
      rw [bind_push,p_add]
      ext z
      rw [bind_apply]
      refine ((posterior μ F x).E_congr (g := fun _ =>
        ((W.p t ⊛ W.p u).shift (A x+B' x)) z) ?_).trans (E_const _ _)
      intro y hy
      obtain ⟨hy,hf⟩ := (posterior_pos_iff μ F hx y).mp hy
      rw [show (L y).push s = _ from shift_pair_sum _ _ _ _,h _ _ hy hx hf]
    have hp : ((posterior μ F x).bind L).AC r :=
      fun _ _ => mul_pos (W.p_pos ht _) (W.p_pos hu _)
    have hb := KL_push_le hp s
    rw [hl,show r.push s = W.p t ⊛ W.p u from pair_sum _ _,← W.p_add,← W.D_eq_KL] at hb
    exact hb
  have hd (x) : (L x).KL r = W.D t (A x) + W.D u (B' x) := by
    rw [D_eq_KL,D_eq_KL]
    exact KL_pair _ _ (fun _ _ => W.p_pos ht _) (fun _ _ => W.p_pos hu _)
  rw [E_sub]
  apply hk.trans
  simp_rw [← hd]
  rw [info_chain,le_sub_iff_add_le]
  exact add_le_add_right (μ.E_mono hr) _

theorem asymmetric_average (T : Grid) {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ T.A)
    (h : ∀ x y, 0 < μ x → 0 < μ y → F x = F y → A x + B' x = A y + B' y) :
    T.law.E (fun u => info μ F (fun x => (W.p (T.time u)).shift (A x))) ≤
      T.law.E (fun u => μ.E (fun x => W.defect (n*T.time u) (B' x) (A x))) +
      (Nat.clog 2 n:ℝ)/T.L * μ.E (fun x => W.D 1 (A x)) +
      3 / ((n:ℝ)*T.L) * μ.E (fun x => W.D 1 (A x+B' x)) := by
  let d (u : T.Index) (x) := W.defect (n*T.time u) (B' x) (A x)
  let e (u : T.Index) (x) := W.D (T.time u) (A x) - W.D (n*T.time u) (A x)
  let g (u : T.Index) (x) :=
    W.D (n*T.time u) (A x+B' x) - W.D ((n+1)*T.time u) (A x+B' x)
  have hu (u : T.Index) :
      info μ F (fun x => (W.p (T.time u)).shift (A x)) ≤
        μ.E (d u) + μ.E (e u) + μ.E (g u) := by
    rw [← E_add,← E_add]
    refine (W.asymmetric μ F A B' (T.time_pos u) (Nat.mul_pos hn (T.time_pos u)) h).trans ?_
    refine μ.E_mono fun x _ => ?_
    dsimp only [d,e,g,defect]
    rw [add_comm (B' x) (A x),Nat.succ_mul,add_comm (T.time u)]
    linarith [le_abs_self (W.D (n*T.time u) (A x) + W.D (n*T.time u) (B' x) -
      W.D (n*T.time u) (A x+B' x))]
  have hE : T.law.E (fun u => μ.E (e u)) ≤
      (Nat.clog 2 n:ℝ)/T.L * μ.E (fun x => W.D 1 (A x)) := by
    rw [E_comm,← E_mul_left]
    exact μ.E_mono fun _ _ => W.telescoping_clog T _ hn
  have hG : T.law.E (fun u => μ.E (g u)) ≤
      3 / ((n:ℝ)*T.L) * μ.E (fun x => W.D 1 (A x+B' x)) := by
    rw [E_comm,← E_mul_left]
    exact μ.E_mono fun _ _ => W.telescoping_fine T _ hn hb
  refine (T.law.E_mono (g := fun u => μ.E (d u) + μ.E (e u) + μ.E (g u))
    (fun u _ => hu u)).trans ?_
  rw [E_add,E_add]
  exact add_le_add (add_le_add le_rfl hE) hG

end Kernel
end Heat
end LogRank
