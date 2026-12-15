module
public import LogRank.Heat.Noise
public import LogRank.Heat.Posterior
public import LogRank.Heat.WordsAverage

/-!
# Information in the independent noisy observations

Split the divergence against product noise into conditional mutual
information and a residual divergence. Mapping the residual to the sum
gives the single divergence at the multiplied time.
-/

@[expose] public section
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω B A : Type} [Fintype Ω] [Fintype A] (μ : Law Ω) (F : Ω → B)

/-- Conditional mutual information between the input and an observation
drawn according to the channel K, given F. -/
def info (K : Ω → Law A) : ℝ :=
  μ.E (fun x => (K x).KL ((posterior μ F x).bind K))

theorem info_nn (K : Ω → Law A) : 0 ≤ info μ F K :=
  μ.le_E_of_forall_le fun _ hx => KL_nonneg (ac_bind _ K (posterior_self μ F hx))

theorem info_chain (K : Ω → Law A) (r : Law A) :
    μ.E (fun x => (K x).KL r) = info μ F K +
      μ.E (fun x => ((posterior μ F x).bind K).KL r) := by
  rw [← E_posterior μ F (fun x => (K x).KL r)]
  simp_rw [KL_chain _ K r]
  rw [E_add,info]
  congr 1
  exact E_fiber μ F (fun x y => (K y).KL ((posterior μ F x).bind K))
    (fun x y _ _ he => by rw [posterior_eq μ F he])

theorem info_le (K : Ω → Law A) (r : Law A) (h : ∀ x, 0 < μ x → (K x).AC r) :
    info μ F K ≤ μ.E (fun x => (K x).KL r) := by
  rw [info_chain]
  refine le_add_of_nonneg_right (μ.le_E_of_forall_le fun x hx => KL_nonneg ?_)
  intro y hy
  obtain ⟨t,ht,hy⟩ := (bind_pos_iff _ K y).mp hy
  exact h t ((posterior_pos_iff μ F hx _).mp ht).1 y hy

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  (Z : Ω → I → G)

/-- Information in Z observed through independent additive noise on each
coordinate, conditional on F. -/
def noiseInfo (w : Law G) : ℝ := info μ F (fun x => w.noisy (Z x))

/-- The sum is determined by F on the actual support. -/
def fixesSum : Prop :=
  ∀ x y, 0 < μ x → 0 < μ y → F x = F y → ∑ i, Z x i = ∑ i, Z y i

theorem posterior_sum (h : fixesSum μ F Z) (w : Law G) {x : Ω} (hx : 0 < μ x) :
    ((posterior μ F x).bind (fun y => w.noisy (Z y))).push (fun a => ∑ i, a i) =
      (w.walk (Fintype.card I)).shift (∑ i, Z x i) := by
  apply ext_E
  intro f
  rw [E_push,E_bind]
  refine (posterior μ F x).E_congr (g := fun _ =>
    ((w.walk (Fintype.card I)).shift (∑ i, Z x i)).E f) ?_ |>.trans (E_const _ _)
  intro y hy
  obtain ⟨hy,he⟩ := (posterior_pos_iff μ F hx y).mp hy
  rw [← E_push _ (fun a : I → G => ∑ i, a i) f,push_noisy_sum,h _ _ hy hx he]

namespace Kernel
variable {η : Law G} (W : Kernel η)

theorem residual {t : ℕ} (ht : 1 ≤ t) (h : fixesSum μ F Z) {x : Ω} (hx : 0 < μ x) :
    W.D (Fintype.card I * t) (∑ i, Z x i) ≤
      ((posterior μ F x).bind (fun y => (W.p t).noisy (Z y))).KL ((W.p t).samples I) := by
  have ha : ((posterior μ F x).bind (fun y => (W.p t).noisy (Z y))).AC ((W.p t).samples I) :=
    fun _ _ => prod_pos fun _ _ => W.p_pos ht _
  have hk := KL_push_le ha (fun a => ∑ i, a i)
  rw [posterior_sum μ F Z h _ hx,push_samples_sum,p,walk_walk] at hk
  rw [W.D_eq_KL]
  exact hk

/-- Fixed-time information estimate (9), without an independence
assumption on the tuple or any restriction on its side information. -/
theorem noiseInfo_le {t : ℕ} (ht : 1 ≤ t) (h : fixesSum μ F Z) :
    noiseInfo μ F Z (W.p t) ≤
      μ.E (fun x => (∑ i, W.D t (Z x i)) - W.D (Fintype.card I * t) (∑ i, Z x i)) := by
  have he := info_chain μ F (fun x => (W.p t).noisy (Z x)) ((W.p t).samples I)
  simp_rw [W.KL_noisy ht] at he
  rw [E_sub,noiseInfo,le_sub_iff_add_le,he]
  exact add_le_add_right (μ.E_mono fun _ hx => W.residual μ F Z ht h hx) _

/-- After averaging, any independent bound on additivity can be used,
including estimates obtained by summing over a list of possible shifts. -/
theorem noiseInfo_average (T : Grid) [Nonempty I] (h : fixesSum μ F Z) :
    T.law.E (fun u => noiseInfo μ F Z (W.p (T.time u))) ≤
      T.law.E (fun u => μ.E (fun x => W.deviation (T.time u) univ (Z x))) +
      (Nat.clog 2 (Fintype.card I):ℝ) / T.L * μ.E (fun x => W.D 1 (∑ i, Z x i)) := by
  let s (x : Ω) := ∑ i, Z x i
  let m := Fintype.card I
  have hl (u : T.Index) :
      noiseInfo μ F Z (W.p (T.time u)) ≤
        μ.E (fun x => W.deviation (T.time u) univ (Z x)) +
        μ.E (fun x => W.D (T.time u) (s x) - W.D (m*T.time u) (s x)) := by
    rw [← E_add]
    refine (W.noiseInfo_le μ F Z (T.time_pos u) h).trans (μ.E_mono fun x _ => ?_)
    have hh := le_abs_self ((∑ i, W.D (T.time u) (Z x i)) - W.D (T.time u) (s x))
    unfold deviation
    dsimp only [s,m] at *
    linarith
  have he := T.law.E_mono
    (f := fun u => noiseInfo μ F Z (W.p (T.time u)))
    (g := fun u => μ.E (fun x => W.deviation (T.time u) univ (Z x)) +
      μ.E (fun x => W.D (T.time u) (s x) - W.D (m*T.time u) (s x)))
    (fun u _ => hl u)
  rw [E_add] at he
  refine he.trans (add_le_add_right ?_ _)
  rw [E_comm,← E_mul_left]
  exact μ.E_mono fun x _ => W.telescoping_clog T _ Fintype.card_pos

end Kernel
end LogRank.Heat
