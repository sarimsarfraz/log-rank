module
public import LogRank.Solvable.Fold.Estimate
public import LogRank.GroupFourier.Weights

/-!
# The two components of discarded probability

A heaviest label can be selected for each good character on an arbitrary
subgroup. Its discarded mass is minimal among all feasible selections.
This identifies the existential formulation of no-fold exactly with
the sum of the bad mass and the collision mass in the restriction.
-/

@[expose] public section
noncomputable section
namespace LogRank.GroupEntropy.Table
open Finset Real
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
variable (P : Table G A) (μ : A → ℝ) (H : Subgroup G) (S : Finset A)

def degreeGood : Finset A := S.filter fun a => ((P.rep a).restrict H).Scalar

def DegreeHeaviest (F : Finset A) : Prop :=
  P.DegreeReps H S F ∧ ∀ a ∈ P.degreeGood H S, ∃ b ∈ F,
    (∀ g ∈ H, P.chi a g = P.chi b g) ∧ μ a ≤ μ b

theorem degree_heaviest_exists : ∃ F, P.DegreeHeaviest μ H S F := by
  let D := P.degreeGood H S
  let label (a : A) : H → ℂ := fun g => P.chi a g
  let T := D.image label
  let row (c : H → ℂ) := D.filter fun a => label a = c
  have h (c : H → ℂ) :
      ∃ b, c ∈ T → b ∈ row c ∧ ∀ a ∈ row c, μ a ≤ μ b := by
    by_cases hc : c ∈ T
    · obtain ⟨b,hb⟩ := (row c).exists_max_image μ (filter_nonempty_iff.mpr (mem_image.mp hc))
      exact ⟨b,fun _ => hb⟩
    exact ⟨P.triv,fun h => (hc h).elim⟩
  choose pick hp using h
  have hp' (c) (hc : c ∈ T) : pick c ∈ D ∧ label (pick c) = c :=
    mem_filter.mp (hp c hc).1
  have hsub : T.image pick ⊆ D := image_subset_iff.mpr fun c hc => (hp' c hc).1
  refine ⟨T.image pick,⟨hsub.trans (filter_subset _ _),?_,?_⟩,?_⟩
  · exact fun a ha => (mem_filter.mp (hsub ha)).2
  · intro a ha b hb he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have hh : label (pick x) = label (pick y) := funext fun g => he g g.property
    exact congrArg pick ((hp' x hx).2.symm.trans (hh.trans (hp' y hy).2))
  intro a ha
  have hc : label a ∈ T := mem_image_of_mem label ha
  exact ⟨pick (label a),mem_image_of_mem pick hc,
    fun g hg => congrFun (hp' _ hc).2.symm ⟨g,hg⟩,
    (hp _ hc).2 _ (mem_filter.mpr ⟨ha,rfl⟩)⟩

def degreeChoice : Finset A := (P.degree_heaviest_exists μ H S).choose

theorem degreeChoice_spec : P.DegreeHeaviest μ H S (P.degreeChoice μ H S) :=
  (P.degree_heaviest_exists μ H S).choose_spec

def badMass := ∑ a ∈ S \ P.degreeGood H S, μ a

def collisionMass := ∑ a ∈ P.degreeGood H S \ P.degreeChoice μ H S, μ a

theorem discard_eq :
    (∑ a ∈ S \ P.degreeChoice μ H S, μ a) =
      P.badMass μ H S + P.collisionMass μ H S := by
  have h := (P.degreeChoice_spec μ H S).1
  have hs : P.degreeChoice μ H S ⊆ P.degreeGood H S :=
    fun a ha => mem_filter.mpr ⟨h.1 ha,h.2.1 a ha⟩
  have ht : P.degreeGood H S ⊆ S := filter_subset _ _
  unfold badMass collisionMass
  linarith only [sum_sdiff (f := μ) hs,sum_sdiff (f := μ) ht,sum_sdiff (f := μ) h.1]

variable {P μ H S} {F R : Finset A}

theorem DegreeHeaviest.optimal (hF : P.DegreeHeaviest μ H S F) (hR : P.DegreeReps H S R)
    (hμ : ∀ a ∈ S, 0 ≤ μ a) :
    (∑ a ∈ S \ F, μ a) ≤ ∑ a ∈ S \ R, μ a := by
  have h (a : A) : ∃ b, a ∈ R → b ∈ F ∧ (∀ g ∈ H, P.chi a g = P.chi b g) ∧ μ a ≤ μ b := by
    by_cases ha : a ∈ R
    · obtain ⟨b,hb⟩ := hF.2 a (mem_filter.mpr ⟨hR.1 ha,hR.2.1 a ha⟩)
      exact ⟨b,fun _ => hb⟩
    exact ⟨P.triv,fun hx => (ha hx).elim⟩
  choose pick hp using h
  have hinj : Set.InjOn pick R := by
    intro a ha b hb he
    apply hR.2.2 a ha b hb
    intro g hg
    rw [(hp _ ha).2.1 g hg,(hp _ hb).2.1 g hg,he]
  have hsub : R.image pick ⊆ F := image_subset_iff.mpr (fun _ ha => (hp _ ha).1)
  have hu : (∑ a ∈ R, μ a) ≤ ∑ a ∈ F, μ a := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun a ha _ => hμ a (hF.1.1 ha)))
    rw [sum_image hinj]
    exact sum_le_sum fun _ ha => (hp _ ha).2.2
  linarith only [hu,sum_sdiff (f := μ) hF.1.1,sum_sdiff (f := μ) hR.1]

theorem discard_le_iff {ε : ℝ} (hμ : ∀ a ∈ S, 0 ≤ μ a) :
    P.badMass μ H S + P.collisionMass μ H S ≤ ε ↔
      ∃ F, P.DegreeReps H S F ∧ (∑ a ∈ S \ F, μ a) ≤ ε := by
  rw [← discard_eq]
  have h := P.degreeChoice_spec μ H S
  exact ⟨fun he => ⟨_,h.1,he⟩,fun ⟨_,hF,he⟩ => (h.optimal hF hμ).trans he⟩

theorem degreeNoFoldSubnormal_iff {B ε : ℝ} (hμ : ∀ a ∈ S, 0 ≤ μ a) :
    P.DegreeNoFoldSubnormal μ S B ε ↔
      ∀ H : Subgroup G, H.IsSubnormal → log (H.index:ℝ) ≤ B →
        P.badMass μ H S + P.collisionMass μ H S ≤ ε := by
  simp_rw [discard_le_iff hμ]
  rfl

/-- Passing to a smaller subgroup cannot reduce the optimal discard. -/
theorem discard_mono {J : Subgroup G} (h : H ≤ J) (hμ : ∀ a ∈ S, 0 ≤ μ a) :
    P.badMass μ J S + P.collisionMass μ J S ≤ P.badMass μ H S + P.collisionMass μ H S := by
  rw [← discard_eq,← discard_eq]
  exact (P.degreeChoice_spec _ _ _).optimal ((P.degreeChoice_spec _ _ _).1.mono h) hμ

variable (P) {A' : Type} [Fintype A'] (Q : Table H A')

/-- The precise normalized drop with full payment for bad labels and
half payment for the other discarded labels. -/
theorem degree_fold_loss (f : G → Bool) (hH : H.IsSubnormal) :
    ∃ g : G,
      Q.degreePotential (cut H g 1 (value f)) + P.magnitude (value f) *
        (P.badMass (P.probability f) H (P.active (value f)) +
          P.collisionMass (P.probability f) H (P.active (value f)) / 2) ≤
        P.degreePotential (value f) := by
  let S := P.active (value f)
  let μ := P.probability f
  let L := P.magnitude (value f)
  have hL : 0 < L := P.magnitude_pos f
  have hn (a) (_ : a ∈ S) : 0 ≤ μ a :=
    div_nonneg (P.weight_nonneg _ _) hL.le
  have he (D : Finset A) : L * (∑ a ∈ D, μ a) = ∑ a ∈ D, P.weight (value f) a := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => mul_div_cancel₀ _ hL.ne'
  obtain ⟨F,hF,g,hg⟩ := P.degree_fold_strong Q (value f) hH
  have ho := (P.degreeChoice_spec μ H S).optimal hF hn
  rw [discard_eq] at ho
  have h₁ := mul_le_mul_of_nonneg_left ho hL.le
  rw [he] at h₁
  have hs : S \ P.degreeGood H S =
      S.filter (fun a => ¬ ((P.rep a).restrict H).Scalar) := by
    ext a
    by_cases ha : a ∈ S <;> simp [degreeGood,ha]
  have h₂ : L * P.badMass μ H S = ∑ a ∈ S.filter
      (fun a => ¬ ((P.rep a).restrict H).Scalar), P.weight (value f) a := by
    rw [badMass,he,hs]
  exact ⟨g,by linarith only [hg,h₁,h₂]⟩

end LogRank.GroupEntropy.Table
