module
public import LogRank.IteratedTrace.Transfer

/-! A multiplicative update as a pair of trace kernels. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}
variable {χ : I → X → Bool} {i : I} {M : X → Y → Bool}

def twist (p : X → Bool) (f : X → ℝ) (x : X) : ℝ := sign (p x) * f x

lemma twist_twist (p : X → Bool) (f : X → ℝ) : twist p (twist p f) = f := by
  funext x
  cases h : p x <;> simp [twist,h,sign]

lemma twist_comm (p q : X → Bool) (f : X → ℝ) :
    twist p (twist q f) = twist q (twist p f) := by
  funext x
  simp only [twist,mul_left_comm]

def Varies (p : X → Bool) (A : Finset X) : Prop := ∀ b : Bool, ∃ x ∈ A, p x = b

lemma flat_or_varies (p : X → Bool) (A : Finset X) :
    (∃ b, ∀ x ∈ A, p x = b) ∨ Varies p A := by
  by_cases hh : Varies p A
  · exact Or.inr hh
  unfold Varies at hh
  push Not at hh
  obtain ⟨b,hb⟩ := hh
  refine Or.inl ⟨!b,fun x hx => ?_⟩
  have hn := hb x hx
  cases b <;> cases h : p x <;> simp_all

variable [Fintype X]

def levels (χ : I → X → Bool) (j : I × Bool) : Finset X :=
  univ.filter fun x => χ j.1 x = j.2

def pair (i : I) (j : Fin 2) : I × Bool := (i,decide (j = 1))

abbrev parts (χ : I → X → Bool) (i : I) := levels χ ∘ pair i

abbrev cross (V : Space X) (A : Finset X) (χ : I → X → Bool) (i : I) :=
  cut V A (parts χ i)

lemma Varies.nonempty (h : Varies (χ i) A) (j : Fin 2) : (A ∩ parts χ i j).Nonempty := by
  obtain ⟨x,hx,he⟩ := h (decide (j = 1))
  exact ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩

theorem join (hf : Fits V A f) (hg : Fits V A (twist (χ i) f)) :
    clip A f ∈ cross V A χ i := by
  have h₀ := mem_cut (L := parts χ i) 0 ((hf.add hg).smul (1/2)) (by
    intro x hx
    have he : χ i x = false := (mem_filter.mp (mem_inter.mp hx).2).2
    simp [twist,he,sign])
  have h₁ := mem_cut (L := parts χ i) 1 ((hf.add (hg.smul (-1))).smul (1/2)) (by
    intro x hx
    have he : χ i x = true := (mem_filter.mp (mem_inter.mp hx).2).2
    simp [twist,he,sign])
  have h := (cross V A χ i).add_mem h₀ h₁
  rw [← map_add] at h
  convert h using 2
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem fits_cross (hf : Fits V A f) (hg : Fits V A (twist (χ i) f)) :
    Fits (cross V A χ i) A f :=
  ⟨_,join hf hg,clip_clip Subset.rfl f⟩

def both (V : Space X) (A : Finset X) (p : X → Bool) : Space X where
  carrier := {g | g ∈ rows V A ∧ twist p g ∈ rows V A}
  zero_mem' := ⟨Submodule.zero_mem _,by simp [show twist p 0 = 0 by funext x; simp [twist]]⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨(rows V A).add_mem hf.1 hg.1,?_⟩
    rw [show twist p (f+g) = twist p f + twist p g by funext x; simp [twist,mul_add]]
    exact (rows V A).add_mem hf.2 hg.2
  smul_mem' := by
    intro c f hf
    refine ⟨(rows V A).smul_mem c hf.1,?_⟩
    rw [show twist p (c • f) = c • twist p f by funext x; simp [twist,mul_left_comm]]
    exact (rows V A).smul_mem c hf.2

omit [Fintype X] in
lemma row_clip {g : X → ℝ} (hg : g ∈ rows V A) : clip A g = g := by
  obtain ⟨u,_,rfl⟩ := hg
  exact clip_clip Subset.rfl _

theorem cross_le (V : Space X) (A : Finset X) (χ : I → X → Bool) (i : I) :
    cross V A χ i ≤ both V A (χ i) := by
  apply Finset.sup_le
  intro j _ g hg
  refine ⟨hg.1,?_⟩
  let b := (pair i j).2
  have he : twist (χ i) g = sign (!b) • g := by
    funext x
    by_cases hx : x ∈ A
    · by_cases hh : χ i x = b
      · have hr : x ∈ A ∩ parts χ i j :=
          mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
        have hz := congrFun (LinearMap.mem_ker.mp hg.2) x
        rw [clip_apply,ite_eq_left hr] at hz
        change g x = 0 at hz
        simp [twist,hz]
      have he : χ i x = !b := by cases h₀ : χ i x <;> cases h₁ : b <;> simp_all
      simp [twist,he]
    have hz := congrFun (row_clip hg.1) x
    simp [clip_apply,hx] at hz
    simp [twist,hz.symm]
  rw [he]
  exact (rows V A).smul_mem _ hg.1

theorem fits_cross_iff : Fits (cross V A χ i) A f ↔ Fits V A f ∧ Fits V A (twist (χ i) f) := by
  refine ⟨?_,fun h => fits_cross h.1 h.2⟩
  rintro ⟨g,hg,he⟩
  obtain ⟨h₁,h₂⟩ := cross_le V A χ i hg
  have h₃ := (row_clip h₁).symm.trans he
  subst g
  refine ⟨h₁,?_⟩
  have hh : clip A (twist (χ i) f) = twist (χ i) (clip A f) := by
    funext x
    by_cases hx : x ∈ A <;> simp [clip_apply,hx,twist]
  rw [Fits,hh]
  exact h₂

end LogRank.IteratedTrace
