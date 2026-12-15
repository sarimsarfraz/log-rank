module
public import LogRank.CharacterMonoid.Walk

/-!
# Choosing a restriction by minimizing a penalized entropy

The minimum exists because the group is finite. One subgroup works
simultaneously for every pair of labels. There is no cost for a union
over all pairs.
-/

@[expose] public section
noncomputable section
namespace LogRank.CharacterMonoid
open GroupEntropy Interaction Finset
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
open Entropy Tensor Real
open scoped Classical
variable {r n : ℕ} {K : ℝ} {S : Finset A} {μ : Law A} {H : Subgroup G}

open Key Entropy.Law

def readChar : Key P → G → ℂ
  | letter a => P.chi a
  | bad => 0

def tag (H : Subgroup G) (x : Key P) : H → ℂ := fun g => readChar x g

theorem coarsen {B D : Subgroup G} {x y : Key P} (hle : D ≤ B)
    (he : tag B x = tag B y) : tag D x = tag D y :=
  funext fun g => congrFun he ⟨g, hle g.property⟩

variable (w : Law (Key P))

def fiber (B : Subgroup G) (a : Key P) : ℝ :=
  w.E fun b => if tag B b = tag B a then 1 else 0

def tagH (B : Subgroup G) : ℝ := -w.E fun a => log (fiber w B a)

theorem fiber_lower (B : Subgroup G) (a : Key P) : w a ≤ fiber w B a := by
  rw [← w.E_indicator a]
  refine w.E_mono fun b _ => ?_
  by_cases h : b = a
  · simp [h]
  rw [ite_eq_right h]
  split <;> simp

theorem fiber_upper (B : Subgroup G) (a : Key P) : fiber w B a ≤ 1 :=
  w.E_le_of_forall_le fun b _ => by split <;> simp

theorem tagH_nonneg (B : Subgroup G) : 0 ≤ tagH w B := by
  apply neg_nonneg.mpr
  exact w.E_le_of_forall_le fun a ha =>
    log_nonpos (ha.trans_le (fiber_lower w B a)).le (fiber_upper w B a)

theorem tagH_le (B : Subgroup G) : tagH w B ≤ w.H := by
  apply neg_le_neg
  exact w.E_mono fun a ha => log_le_log ha (fiber_lower w B a)

variable {B D : Subgroup G}

theorem fiber_mono (hs : D ≤ B) (a : Key P) : fiber w B a ≤ fiber w D a := by
  refine w.E_mono fun b _ => ?_
  split
  next h => rw [ite_eq_left (coarsen (P := P) hs h)]
  split <;> simp

theorem fiber_disjoint (hs : D ≤ B) {a b : Key P}
    (hh : tag D a = tag D b) (hne : tag B a ≠ tag B b) :
    fiber w B a + fiber w B b ≤ fiber w D a := by
  unfold fiber
  rw [← E_add]
  refine w.E_mono fun c _ => ?_
  by_cases ha : tag B c = tag B a
  · have hb : tag B c ≠ tag B b := fun h => hne (ha.symm.trans h)
    rw [ite_eq_left ha,ite_eq_right hb,ite_eq_left (coarsen (P := P) hs ha),add_zero]
  rw [ite_eq_right ha,zero_add]
  split
  next hb => rw [ite_eq_left ((coarsen (P := P) hs hb).trans hh.symm)]
  split <;> simp

theorem log_gain (hs : D ≤ B) {a b : Key P}
    (hh : tag D a = tag D b) (hne : tag B a ≠ tag B b)
    (ha : 0 < w a) (hb : 0 < w b) :
    1 ≤ (log (fiber w D a) - log (fiber w B a)) +
        (log (fiber w D b) - log (fiber w B b)) := by
  have ha' := ha.trans_le (fiber_lower w B a)
  have hb' := hb.trans_le (fiber_lower w B b)
  have hd := ha.trans_le (fiber_lower w D a)
  have he : fiber w D b = fiber w D a := by simp only [fiber,hh]
  have h₁ := log_le_sub_one_of_pos (div_pos ha' hd)
  have h₂ := log_le_sub_one_of_pos (div_pos hb' hd)
  rw [log_div ha'.ne' hd.ne'] at h₁
  rw [log_div hb'.ne' hd.ne'] at h₂
  have hsum := (div_le_one hd).mpr (fiber_disjoint w hs hh hne)
  rw [add_div] at hsum
  rw [he]
  linarith



def Preferred (K : ℝ) (H : Subgroup G) : Prop :=
  log H.index ≤ K^206 ∧
    ∀ J : Subgroup G, log J.index ≤ log H.index + K^121 →
      tagH w H - tagH w J ≤ (K^79)⁻¹

theorem preferred_exists (hk : 1 ≤ K) (he : w.H ≤ K^6) :
    ∃ H, Preferred w K H := by
  have hk' : 0 < K := zero_lt_one.trans_le hk
  let score (H : Subgroup G) := log H.index + tagH w H * K^200
  let := Fintype.ofFinite (Subgroup G)
  obtain ⟨H,_,hH⟩ := univ.exists_min_image score (univ_nonempty)
  refine ⟨H,?_,?_⟩
  · have hm := hH ⊤ (mem_univ _)
    simp only [score,Subgroup.index_top,Nat.cast_one,log_one,zero_add] at hm
    have ht := mul_le_mul_of_nonneg_right ((tagH_le w ⊤).trans he)
      (show 0 ≤ K^200 by positivity)
    rw [← pow_add] at ht
    exact (le_add_of_nonneg_right (mul_nonneg (tagH_nonneg w H)
      (show 0 ≤ K^200 by positivity))).trans (hm.trans ht)
  intro J hj
  have hm := hH J (mem_univ _)
  unfold score at hm
  have h : (tagH w H - tagH w J)*K^200 ≤ K^121 := by linarith only [hm,hj]
  apply (mul_le_mul_iff_left₀ (show 0 < K^200 by positivity)).mp
  refine h.trans_eq ?_
  rw [show 200 = 79+121 by decide,pow_add,inv_mul_cancel_left₀ (by positivity)]

end LogRank.CharacterMonoid
