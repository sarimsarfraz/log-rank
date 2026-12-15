module
public import LogRank.AltChart.Away
public import LogRank.Coordinate.Range

/-! Composing two charts while carrying the marked points. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

/-- Every local permutation uses at most eight points. -/
def alphabet : ℕ := Nat.factorial 8
lemma alphabet_pos : 1 ≤ alphabet := Nat.factorial_pos _

def Tracks (p : T →* Alt I α) (a : G → T) (cost : Marks I α → ℕ) : Prop :=
  ∀ S, ∃ d : G → T, Reads alphabet (cost S) d ∧ ∀ x, (d x)⁻¹ * a x ∈ away p S

def Covers (p : T →* Alt I α) (D : Set (Alt I α)) (cost : Marks I α → ℕ) : Prop :=
  ∃ (Γ : Type) (_ : CommGroup Γ) (_ : Fintype Γ) (a : Γ → T),
    Set.range (p ∘ a) = D ∧ Tracks p a cost

variable {p : T →* Alt I α} {D E : Set (Alt I α)} {c e r : Marks I α → ℕ}

theorem Tracks.mul {a : G → T} {b : H → T} (ha : Tracks p a c) (hb : Tracks p b e)
    (hs : ∀ S y, c (move (p (b y)) S) = c S)
    (hu : ∀ S, e S + c S ≤ r S) : Tracks p (fun z : G × H => a z.1 * b z.2) r := by
  intro S
  obtain ⟨v,hv,hb'⟩ := hb S
  have h (t : Set.range v) : ∃ u : G → T, Reads alphabet (c S) u ∧
      ∀ x, (u x)⁻¹*a x ∈ away p (move (p t.val) S) := by
    obtain ⟨y,hy⟩ := t.property
    obtain ⟨u,hu,hf⟩ := ha (move (p t.val) S)
    rw [← hy,away_move (hb' y),hs] at hu
    exact ⟨u,hu,hf⟩
  choose u hu' uh using h
  refine ⟨fun z => u (Set.rangeFactorization v z.2) z.1 * v z.2,?_,
    fun z => compose (uh (Set.rangeFactorization v z.2) z.1) (hb' z.2)⟩
  apply Reads.weaken _ (hu S)
  exact (hv.range.precomp (MonoidHom.snd G H)).bind
    (fun t z => u t z.1 * t.val) (fun t =>
      ((hu' t).precomp (MonoidHom.fst G H)).map (fun s => s * t.val))

theorem Covers.mul (ha : Covers p D c) (hb : Covers p E e)
    (hs : ∀ S y, y ∈ E → c (move y S) = c S)
    (hu : ∀ S, e S + c S ≤ r S) : Covers p (D * E) r := by
  obtain ⟨G,_,_,a,rfl,ha'⟩ := ha
  obtain ⟨H,_,_,b,rfl,hb'⟩ := hb
  refine ⟨G × H,inferInstance,inferInstance,_,?_,
    ha'.mul hb' (fun S y => hs S _ (Set.mem_range_self y)) hu⟩
  ext g
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨_,Set.mem_range_self x,_,Set.mem_range_self y,(map_mul p (a x) (b y)).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    exact ⟨(x,y),map_mul p (a x) (b y)⟩

theorem Covers.one (p : T →* Alt I α) (c : Marks I α → ℕ) : Covers p {1} c := by
  refine ⟨Unit,inferInstance,inferInstance,fun _ => 1,?_,?_⟩
  · simp [Function.comp_def]
  intro S
  exact ⟨_,Reads.const 1,fun _ => by simp⟩

theorem Covers.inflate (h : Covers p D c) (h' : ∀ S, c S ≤ e S) : Covers p D e := by
  obtain ⟨G,_,_,a,ha,h⟩ := h
  refine ⟨G,inferInstance,inferInstance,a,ha,fun S => ?_⟩
  obtain ⟨d,hd,ht⟩ := h S
  exact ⟨d,hd.weaken (h' S),ht⟩

end LogRank.AltChart
