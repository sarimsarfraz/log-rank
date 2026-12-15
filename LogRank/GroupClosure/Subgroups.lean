module

public import LogRank.GroupClosure.Control

/-!
# Admissible subgroups and uniqueness

Intersections of a fixed finite number of kernels cost a bounded multiple
of the log image scale. After restricting to one such subgroup, a positive
refinement can keep certified labels in a common set of good representatives.
-/

@[expose] public section
noncomputable section

namespace LogRank

open Filter Finset Parent Fusion
open scoped Classical ComplexConjugate

namespace GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

theorem theta_pair {a b c e : A} (h : P.key a + P.key b = P.key c + P.key e) (g : G) :
    P.theta a g * P.theta b g = P.theta c g * P.theta e g := by
  have h₁ := P.key_pair_eq h 1
  simp only [chi_one] at h₁
  simp only [theta,div_mul_div_comm,h₁,P.key_pair_eq h]

theorem theta_ker {a : A} {g : G} (h : g ∈ (P.rep a).ker) : P.theta a g = 1 := by
  have he : P.chi a g = P.chi a 1 := ((P.rep a).chi_id_iff g).mpr (((P.rep a).mem_ker g).mp h)
  simpa only [theta,he] using P.theta_one a

theorem full_theta_eq {a b : A} {H : Subgroup G} (ha : (P.rep a).Full H)
    (hb : (P.rep b).Full H) (h : ∀ g ∈ H, P.theta a g = P.theta b g) :
    ∀ g ∈ H, P.chi a g = P.chi b g := by
  have hs (g : G) (hg : g ∈ H) : P.dim b * P.chi a g = P.dim a * P.chi b g := by
    have he := (div_eq_div_iff (P.dim_ne a) (P.dim_ne b)).mp (h g hg)
    rwa [mul_comm (P.chi a g),mul_comm (P.chi b g)] at he
  have he : (P.dim b : ℂ)^2 * Fintype.card H = (P.dim a : ℂ)^2 * Fintype.card H := by
    rw [← P.full_scale_energy b ha,← P.full_scale_energy a hb]
    exact sum_congr rfl fun g _ => by rw [hs g g.property]
  have he' : (P.dim b)^2 = (P.dim a)^2 :=
    by exact_mod_cast mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) he
  have hd : P.dim b = P.dim a := by nlinarith
  intro g hg
  have hc := hs g hg
  rw [hd] at hc
  exact mul_left_cancel₀ (P.dim_ne a) hc

end GroupEntropy.Table

namespace GroupClosure

open GroupEntropy.Table

abbrev Region (X : Model) := ∀ i, Subgroup (X.G i)

variable {X : Model}

/-- A fixed finite multiple of the image budget suffices eventually. -/
def Admissible (H : Region X) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ i in U, bits (H i).index ≤ c * (X.atIndex i).B

variable {H D : Region X}

lemma Admissible.top (X : Model) : Admissible (X := X) ⊤ :=
  ⟨0,le_rfl,Eventually.of_forall fun _ => by simp [bits]⟩

lemma Admissible.inf (hH : Admissible H) (hD : Admissible D) : Admissible (H ⊓ D) := by
  obtain ⟨c,hc,h⟩ := hH
  obtain ⟨d,hd,h'⟩ := hD
  refine ⟨c+d,add_nonneg hc hd,?_⟩
  filter_upwards [h,h'] with i hi hi'
  rw [add_mul]
  exact (bits_index_inf _ _).trans (add_le_add hi hi')

lemma Admissible.room (hH : Admissible H) :
    ∀ᶠ i in U, bits (H i).index + (X.atIndex i).B ≤ (X.atIndex i).K * (X.atIndex i).B := by
  obtain ⟨c,hc,h⟩ := hH
  filter_upwards [h,eventually_large_K X (c+1)] with i hi hk
  have hh := mul_le_mul_of_nonneg_right hk.le (X.atIndex i).hB
  rw [add_mul,one_mul] at hh
  exact (add_le_add_left hi _).trans hh

lemma Admissible.kernel (a : ∀ i, X.A i) (ha : ∀ᶠ i in U, a i ∈ (X.atIndex i).S) :
    Admissible (X := X) (fun i => ((X.P i).rep (a i)).ker) := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [ha] with i hi
  rw [one_mul,← imageSize_eq]
  exact (X.atIndex i).images _ hi

lemma Admissible.kill {V : Type} (F : Finset V) (a : V → ∀ i, X.A i)
    (ha : ∀ v ∈ F, ∀ᶠ i in U, a v i ∈ (X.atIndex i).S) :
    ∃ D : Region X, Admissible D ∧ ∀ i, ∀ v ∈ F, D i ≤ ((X.P i).rep (a v i)).ker := by
  induction F using Finset.induction_on with
  | empty => exact ⟨⊤,.top X,by simp⟩
  | @insert v F hv ih =>
    obtain ⟨D,hD,hd⟩ := ih fun x hx => ha x (mem_insert_of_mem hx)
    have hk := Admissible.kernel (a v) (ha v (mem_insert_self _ _))
    refine ⟨_,hD.inf hk,?_⟩
    intro i x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact inf_le_right
    exact inf_le_left.trans (hd i x hx)

lemma Admissible.representatives (hH : Admissible H) :
    ∃ F : ∀ i, Finset (X.A i), (∀ᶠ i in U,
      (X.P i).Representatives (H i) (X.atIndex i).S (F i)) ∧
      ∀ᶠ i in U, avg (X.p i) (fun a => mark (a ∉ F i)) ≤ (X.atIndex i).K⁻¹ := by
  have he : ∀ᶠ i in U, ∃ F, (X.P i).Representatives (H i) (X.atIndex i).S F ∧
      (∑ a ∈ (X.atIndex i).S \ F, X.p i a) ≤ (X.atIndex i).K⁻¹ := by
    filter_upwards [hH.room] with i hi
    exact (X.atIndex i).flat _ ((le_add_of_nonneg_right (X.atIndex i).hB).trans hi)
  obtain ⟨F,h⟩ := late_choice he
  refine ⟨F,h.mono fun _ hi => hi.1,?_⟩
  filter_upwards [h] with i hi
  refine le_trans ?_ hi.2
  let p : Entropy.Law (X.A i) := ⟨X.p i,(X.atIndex i).law.1,(X.atIndex i).law.2⟩
  rw [← GroupEntropy.fail_mem_eq p _ _ (fun a ha => ((X.atIndex i).supp a).mpr ha.ne')]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ F i <;> simp [mark,ha,p]

end GroupClosure
end LogRank
