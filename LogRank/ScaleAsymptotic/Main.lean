module
public import LogRank.ScaleAsymptotic.Matrices
public import LogRank.ScaleAsymptotic.Rate
public import LogRank.ScaleBridge.Heavy

/-!
# Uniform large-rank consequences of the scale bound

The threshold in each comparison is independent of the dimensions, the
matrix, the real encoding and the joint law of the two indices.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAsymptotic
open Filter Matrix Real

/-- With ordinary iterated natural logarithms one can take rank at least four. -/
theorem large_rank (h : ScaleBound) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      (g : Bool → ℝ), Function.Injective g → ∀ f : X → Y → Bool,
      let r := ((Matrix.of fun x y => g (f x y)).rank : ℝ)
      let B := exp (C * log r * exp (-c * √(log (log r))))
      4 ≤ r → (∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ B) ∧ JointRectangle f B := by
  obtain ⟨C,c,hC,hc,h⟩ := h
  refine ⟨2*C,c,by positivity,hc,?_⟩
  intro X Y _ _ g hg f r B hr
  obtain ⟨n,hn,hb⟩ := (h g hg f).1
  have hu := hb.trans (unshifted hC hc hr)
  exact ⟨⟨n,hn,hu⟩,hn.joint hu⟩

/-- Strict communication bound at every sufficiently large rank, with
the corresponding lower bound on monochromatic rectangle mass. -/
def EventuallyBelow (B : ℝ → ℝ) : Prop :=
  ∃ R : ℝ, 4 ≤ R ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ), Function.Injective g → ∀ f : X → Y → Bool,
    let r := ((Matrix.of fun x y => g (f x y)).rank : ℝ)
    R ≤ r → (∃ n : ℕ, Protocol f n ∧ (n:ℝ) < B r) ∧ JointRectangle f (B r)

theorem of_eventual (h : ScaleBound) {B : ℝ → ℝ}
    (hb : ∀ C c : ℝ, 0 < C → 0 < c → ∀ᶠ r : ℝ in atTop, scaleRate C c r < B r) :
    EventuallyBelow B := by
  obtain ⟨C,c,hC,hc,h⟩ := h
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hb C c hC hc)
  refine ⟨max 4 R,le_max_left _ _,?_⟩
  intro X Y _ _ g hg f r hr
  obtain ⟨n,hn,hn'⟩ := (h g hg f).1
  have hu := hn'.trans_lt (hR r ((le_max_right _ _).trans hr))
  exact ⟨⟨n,hn,hu⟩,hn.joint hu.le⟩

variable {ε δ : ℝ}

/-- The multiplier of the comparison exponent can be arbitrarily small. -/
theorem gain (h : ScaleBound) (A : ℝ) (hε : 0 < ε) :
    EventuallyBelow (fun r => r^(ε / (log (log r))^A)) :=
  of_eventual h fun _ _ hC hc => eventual_gain hC hc A hε

/-- In particular the bound improves on every fixed power of the
iterated logarithm in the denominator of the exponent. -/
theorem strict (h : ScaleBound) (A : ℝ) :
    EventuallyBelow (fun r => r^(1 / (log (log r))^A)) :=
  gain h A zero_lt_one

/-- Both multipliers may be chosen independently. -/
theorem little_o_with (h : ScaleBound) (A : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    EventuallyBelow (fun r => ε * r^(δ / (log (log r))^A)) := by
  refine of_eventual h ?_
  intro C c hC hc
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (ratio_tends_to_zero hC hc A hδ).eventually_lt_const hε] with r hr hu
  exact (div_lt_iff₀ (by positivity)).mp hu

/-- Uniform little-o form for protocols and their heaviest rectangles. -/
theorem little_o (h : ScaleBound) (A : ℝ) (hε : 0 < ε) :
    EventuallyBelow (fun r => ε * r^(1 / (log (log r))^A)) :=
  little_o_with h A hε zero_lt_one

end LogRank.ScaleAsymptotic
