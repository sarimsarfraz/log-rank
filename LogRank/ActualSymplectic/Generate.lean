module

public import LogRank.ActualSymplectic.Transvection

/-!
# Symplectic generation by increasing the fixed space
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualSymplectic
open Matrix Subgroup Finset
open scoped Classical Matrix commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

lemma simultaneous {x y : Vec n F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z, B x z ≠ 0 ∧ B y z ≠ 0 := by
  obtain ⟨u,hu⟩ := pair_ne hx
  obtain ⟨v,hv⟩ := pair_ne hy
  by_cases h : B x v = 0
  · by_cases h' : B y u = 0
    · exact ⟨u+v,by simp [h,hu],by simp [h',hv]⟩
    exact ⟨u,hu,h'⟩
  exact ⟨v,h,hv⟩

lemma to_neighbor {x y : Vec n F} (h : B x y ≠ 0) :
    act (T (y-x) (B x y)⁻¹) x = y := by
  rw [act_T,B_sub',B_self,sub_zero,inv_mul_cancel₀ h,one_smul,add_sub_cancel]

/-- Two transvections take any nonzero vector to any other one. -/
theorem transitive {x y : Vec n F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : symplecticGroup n F, act g x = y := by
  obtain ⟨z,hu,hv⟩ := simultaneous hx hy
  have hh : B z y ≠ 0 := by rw [B_swap]; exact neg_ne_zero.mpr hv
  exact ⟨T (y-z) (B z y)⁻¹ * T (z-x) (B x z)⁻¹,by
    rw [act_mul,to_neighbor hu,to_neighbor hh]⟩

def fixed (g : symplecticGroup n F) : Set (Vec n F) := {x | act g x = x}

lemma preserve (g : symplecticGroup n F) (x : Vec n F) (a : F) :
    fixed g ⊆ fixed (T (x - act g x) a * g) := by
  intro y hy
  have he : act g y = y := hy
  have ho : B y (x - act g x) = 0 := by
    rw [B_sub',← B_act y x g,he,sub_self]
  change act _ _ = _
  rw [act_mul,he,T_fixed a ho]

lemma enlarge (g : symplecticGroup n F) (x : Vec n F) (hx : B (act g x) x ≠ 0) :
    fixed g ⊂ fixed (T (x - act g x) (B (act g x) x)⁻¹ * g) := by
  refine ⟨preserve _ _ _,fun hle => ?_⟩
  have he : act g x = x := hle (show act (_ * g) x = x by rw [act_mul,to_neighbor hx])
  exact hx (by rw [he,B_self])

/-- If every vector is orthogonal to its image, a preliminary transvection
preserving all fixed vectors creates a nonorthogonal displacement. -/
lemma prepare (g : symplecticGroup n F) (hg : g ≠ 1)
    (h : ∀ x, B (act g x) x = 0) :
    ∃ x y : Vec n F, B (act (T (y-act g y) 1 * g) x) x ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x, act g x ≠ x := by
    by_contra! he
    exact hg (act_ext fun y => (he y).trans (act_one y).symm)
  obtain ⟨y,hy⟩ := pair_ne (sub_ne_zero.mpr hx)
  rw [B_sub] at hy
  have hm : B (act g y) x + B (act g x) y = 0 := by
    have he := h (x+y)
    simp only [act_add,B_add,B_add',h,zero_add,add_zero] at he
    exact he
  have ha : B (act g x) (y - act g y) ≠ 0 := by rwa [B_sub',B_act]
  have hb : B (y - act g y) x ≠ 0 := by
    rwa [B_sub,B_swap y x,eq_neg_of_add_eq_zero_left hm,sub_neg_eq_add,neg_add_eq_sub]
  refine ⟨x,y,?_⟩
  rw [act_mul,act_T,B_add,h,zero_add,B_smul,one_mul]
  exact mul_ne_zero ha hb

/-- Each nonidentity element can be multiplied on the left by a word of
length at most two to strictly increase its set of fixed vectors. -/
lemma improve (H : Subgroup (symplecticGroup n F)) (ht : ∀ u a, T u a ∈ H)
    (g : symplecticGroup n F) (hg : g ≠ 1) : ∃ t ∈ H, fixed g ⊂ fixed (t * g) := by
  by_cases h : ∀ x, B (act g x) x = 0
  · obtain ⟨x,y,he⟩ := prepare g hg h
    let q := T (y - act g y) 1 * g
    refine ⟨_,H.mul_mem (ht (x - act q x) (B (act q x) x)⁻¹) (ht (y - act g y) 1),?_⟩
    rw [mul_assoc]
    exact (preserve g y 1).trans_ssubset (enlarge _ x he)
  push Not at h
  obtain ⟨x,hx⟩ := h
  exact ⟨_,ht _ _,enlarge g x hx⟩

theorem generate [Finite F] (H : Subgroup (symplecticGroup n F)) (ht : ∀ u a, T u a ∈ H) :
    H = ⊤ := by
  apply top_unique
  intro g _
  let s : Set (Set (Vec n F)) := {S | ∃ h ∈ H, S = fixed (h*g)}
  have hs : s.Nonempty := ⟨_,1,H.one_mem,rfl⟩
  obtain ⟨_,⟨h,hh,rfl⟩,hm⟩ := (Set.toFinite s).exists_maximal hs
  by_cases he : h*g = 1
  · exact (eq_inv_of_mul_eq_one_right he).symm ▸ H.inv_mem hh
  obtain ⟨t,ht',hle,hlt⟩ := improve H ht (h*g) he
  exact False.elim (hlt (hm ⟨t*h,H.mul_mem ht' hh,by rw [mul_assoc]⟩ hle))

#print axioms generate

end LogRank.ActualSymplectic
