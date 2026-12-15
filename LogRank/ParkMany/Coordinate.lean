module
public import LogRank.Marton.Submod
public import LogRank.DyadicPrice.Mean

/-! Entropy of a tuple on a fixed sum, including the saving from each redundant coordinate. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Many
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton LogRank.Dyadic

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I]

/-- A tuple law on the indicated fiber of the addition map. -/
def Fixed (μ : Law (I → G)) (h : G) : Prop := ∀ x, 0 < μ x → ∑ i, x i = h

def coord (μ : Law (I → G)) (i : I) := μ.push (fun t => t i)

def entropySum (μ : Law (I → G)) := ∑ i, (coord μ i).H

omit [AddCommGroup G] in
theorem joint_le (μ : Law (I → G)) : μ.H ≤ entropySum μ := by
  have hp (x : I → G) (hx : 0 < μ x) (i : I) : 0 < coord μ i (x i) :=
    hx.trans_le (μ.le_push (fun t => t i) x)
  have ha : μ.AC (tensor (coord μ)) := fun x hx => prod_pos (fun i _ => hp x hx i)
  have he : μ.E (fun x => log (tensor (coord μ) x)) = -entropySum μ := by
    have h₁ : μ.E (fun x => log (tensor (coord μ) x)) =
        μ.E (fun x => ∑ i, log (coord μ i (x i))) :=
      μ.E_congr fun x hx => log_prod fun i _ => (hp x hx i).ne'
    rw [h₁,E_sum,entropySum,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => (μ.E_push (fun x => x i)
      (fun z => log (coord μ i z))).symm.trans (E_log (coord μ i))
  have h := KL_nonneg ha
  rw [KL,E_sub,E_log,he] at h
  linarith

omit [AddCommGroup G] in
theorem cond_le {Ω A : Type} [Fintype Ω] (μ : Law Ω) (F : Ω → A) (X : Ω → I → G) :
    condH μ F X ≤ ∑ i, condH μ F (fun t => X t i) := by
  simp only [condH_eq]
  rw [← E_sum]
  refine μ.E_mono fun t _ => (joint_le _).trans_eq ?_
  simp only [entropySum,coord,push_comp,Function.comp_def]

variable {μ : Law (I → G)} {h : G}

theorem Fixed.coord_le (hm : Fixed μ h) (i : I) :
    μ.H + (coord μ i).H ≤ entropySum μ := by
  let drop := fun x : I → G => Function.update x i 0
  have he : (μ.push drop).H = μ.H := by
    refine Eq.trans ?_ (H_inj μ (F := id) Function.injective_id)
    refine H_eq μ fun x y hx hy => ?_
    constructor
    · intro hu
      have hne (j : I) (hj : j ≠ i) : x j = y j := by
        simpa only [drop,Function.update_of_ne hj] using congrFun hu j
      have hs := (hm x hx).trans (hm y hy).symm
      have ht : ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, y j :=
        sum_congr rfl fun j hj => hne j (mem_erase.mp hj).1
      rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ y (mem_univ i),ht] at hs
      funext j
      by_cases hj : j = i
      · subst j
        exact add_right_cancel hs
      exact hne j hj
    · exact fun h' => congrArg drop h'
  have he' (j : I) : (coord (μ.push drop) j).H =
      if j = i then 0 else (coord μ j).H := by
    rw [coord,push_comp]
    by_cases hj : j = i
    · subst j
      simp only [drop,Function.comp_def,Function.update_self,ite_true]
      have ha : μ.push (fun _ => (0:G)) = atom 0 := bind_const _ _
      rw [ha,H_atom]
    · simp only [drop,Function.comp_def,Function.update_of_ne hj,ite_eq_right hj,coord]
  have h₁ := joint_le (μ.push drop)
  rw [he,entropySum] at h₁
  simp_rw [he'] at h₁
  rw [entropySum,← sum_erase_add _ _ (mem_univ i)]
  refine add_le_add (h₁.trans_eq ?_) le_rfl
  rw [← sum_erase_add _ _ (mem_univ i),ite_eq_left rfl,add_zero]
  exact sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1

theorem Fixed.total_le (hm : Fixed μ h) :
    (Fintype.card I:ℝ)*μ.H + entropySum μ ≤ (Fintype.card I:ℝ)*entropySum μ := by
  have he := sum_le_sum (s := univ) fun i _ => hm.coord_le i
  rw [sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at he
  exact he

end LogRank.Park.Many
