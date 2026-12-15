module
public import LogRank.BinaryPencil.Walsh

/-! The linear and quadratic feature vectors form a Sidon set over the binary field. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I : Type}


lemma feature_oriented {u v p q : I → F}
    (h : feature u + feature v = feature p + feature q)
    {i : I} (hne : u i ≠ v i) (hi : u i = p i) : u = p ∧ v = q := by
  have hl (j : I) : u j + v j = p j + q j := congrFun h (.inl j)
  have hm (j : I) : u i * u j + v i * v j = p i * p j + q i * q j := congrFun h (.inr (i,j))
  have he : v i = q i := by
    have hc := hl i
    rw [hi] at hc
    exact add_right_inj _ |>.mp hc
  have hp : u = p := by
    funext j
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    calc
      _ = u i * u j + v i * v j - v i * (u j + v j) := by ring
      _ = _ := by rw [hm,hl,hi,he];ring
  refine ⟨hp,funext fun j => ?_⟩
  have hc := hl j
  rw [hp] at hc
  exact add_right_inj _ |>.mp hc

theorem feature_sidon {u v p q : I → F} (h₀ : u ≠ v)
    (h : feature u + feature v = feature p + feature q) : Same u v p q := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h₀
  have h' : u i = p i ∨ v i = p i := by
    rcases bit_cases (u i) with hu|hu <;> rcases bit_cases (v i) with hv|hv <;>
      rcases bit_cases (p i) with hp|hp <;> simp_all
  rcases h' with ho|ho
  · exact Or.inl (feature_oriented h hi ho)
  have hr := feature_oriented ((add_comm _ _).trans h) hi.symm ho
  exact Or.inr hr.symm

variable [Fintype I]

lemma feature_dot (b : I ⊕ (I × I) → F) (z : I → F) :
    b ⬝ᵥ feature z = poly 0 (fun i => b (.inl i)) (fun i j => b (.inr (i,j))) z := by
  simp only [dotProduct,feature,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Sum.elim_inl,Sum.elim_inr,poly,smul_eq_mul,zero_add]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add,mul_sum,mul_comm (b (.inl i))]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => by ring)

variable {X Y U V : Type} [Fintype U] [Fintype V]

lemma full_of_private {A : (I → F) → Matrix U V F}
    {u : X → U → F} {v : Y → V → F} {p : X → (I → F) → F} {q : Y → (I → F) → F}
    (x₀ : X) (y₀ : Y)
    (h : ∀ (b : I → F) (c : I → I → F), ∃ x, u x = u x₀ ∧
      ∀ z, p x z = p x₀ z + poly 0 b c z) :
    FullShifts (exponent A u v p q) := by
  refine ⟨exponent A u v p q x₀ y₀,fun b => ?_⟩
  obtain ⟨x,hx,hp⟩ := h (fun i => b (.inl i)) (fun i j => b (.inr (i,j)))
  exact ⟨x,y₀,fun z => by rw [exponent,exponent,hx,hp,feature_dot];abel⟩

lemma phase_ne_zero (z : F) : phase z ≠ 0 := by unfold phase;split <;> norm_num

theorem one_frequency : OneFrequency := by
  intro I X Y _ E a h hs
  obtain ⟨w,hw⟩ := h
  let v (z : I → F) := a z * phase (w z)
  have h' (b : I ⊕ (I × I) → F) : (∑ z, v z * phase (b ⬝ᵥ feature z))^2 = 1 := by
    obtain ⟨x,y,he⟩ := hw b
    simpa only [he,phase_add,v,mul_assoc] using hs x y
  obtain ⟨z,hz⟩ : ∃ z, v z ≠ 0 := by
    by_contra! hc
    have := h' 0
    simp [hc] at this
  have ht (t) (hne : t ≠ z) : v t = 0 := by
    by_contra hh
    obtain ⟨p,q,hpq,he⟩ := pair_collision feature v h' hne hh hz
    exact hpq (feature_sidon hne he)
  refine ⟨z,?_,fun t h₀ => (mul_eq_zero.mp (ht t h₀)).resolve_right (phase_ne_zero _)⟩
  have hb := h' 0
  rw [sum_eq_single z] at hb
  · simpa only [v,mul_pow,square_phase,mul_one] using hb
  · exact fun t _ h₀ => by rw [ht t h₀,zero_mul]
  exact fun h₀ => False.elim (h₀ (mem_univ _))

theorem full_shift_protocol : FullShiftProtocol := by
  intro I U V X Y _ _ _ A u v p q s a h hs f hf
  obtain ⟨z,hz,he⟩ := one_frequency _ a h (by
    intro x y
    rw [← hf]
    cases f x y <;> norm_num [sign])
  let out (c : F) := decide (a z * phase c = 1)
  have ho (x y) : out (exponent A u v p q x y z) = f x y := by
    have hv := hf x y
    rw [sum_eq_single z] at hv
    · unfold out
      rw [← hv]
      cases f x y <;> norm_num [sign]
    · exact fun t _ h₀ => by rw [he t h₀,zero_mul]
    exact fun h₀ => False.elim (h₀ (mem_univ _))
  have ht : ValueProtocol (fun x y => exponent A u v p q x y z) (s+2) :=
    single (A z) u v (fun x => p x z) (fun y => q y z) (hs z)
  simpa only [ho] using decide_with ht out

end LogRank.BinaryPencil
