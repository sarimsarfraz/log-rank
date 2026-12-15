module
public import LogRank.ScaleBalance.Events
public import LogRank.SongBridge.Boxes

/-! A rectangle or a matched factorization with large scale. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer Entropy.Law Fractional SongZhang.Bridge
variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

variable {Θ : Mat V} {c : ℝ}

theorem small_rectangle (hm : ∀ x y, (M x y)^2 = 1)
    (hs : Matched p s Θ b) (ht : Matched q t Θ b)
    (hr : Represents M p q L s t) (hl : 64 * L^2 ≤ b) (hb : 0 < b)
    (he : M.rank * exp (-b) ≤ 1/2)
    (hp : Change p₀ p c) (hq : Change q₀ q c) : Large M p₀ q₀ (c+4) := by
  obtain ⟨z,hz⟩ := q.exists_pos
  let B := univ.filter fun y => 0 < q y
  obtain ⟨S,hS,hd,hspan⟩ := basis_exists Mᵀ B univ
  have hs' (y) (hy : y ∈ S) := (mem_filter.mp (hS hy)).2
  have hc (y : Y) : ∃ d : ℝ, y ∈ S →
      p.prob (fun x => M x z * M x y ≠ d) ≤ exp (-b) := by
    by_cases hy : y ∈ S
    · obtain ⟨d,e⟩ := predict hs hb hl hm hr ht.bound z y hz (hs' y hy)
      exact ⟨d,fun _ => e⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose d hd' using hc
  have hcard : S.card ≤ M.rank := by
    rw [hd,rankOn]
    exact (rank_submatrix_le _ _ _).trans_eq (rank_transpose M)
  let A := fun x => ∀ y ∈ S, M x z * M x y = d y
  have ha : 1/2 ≤ p.prob A := simultaneous p S
    (fun y x => M x z * M x y = d y) hd'
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (exp_pos _).le).trans he)
  obtain ⟨a,ha'⟩ := majority p A (fun x => M x z) (fun x => hm x z)
  let P := fun x => A x ∧ 0 < p x ∧ M x z = a
  have hP : 1/4 ≤ p.prob P := by dsimp only [P]; linarith
  obtain ⟨w,hw⟩ := witness p P (by linarith)
  have hw' : M w z ≠ 0 := fun h => by simpa [h] using hm w z
  have hrow (x y) (hx : P x) (hy : 0 < q y) : M x y = M w y := by
    obtain ⟨f,hf⟩ := hspan y (mem_filter.mpr ⟨mem_univ _,hy⟩)
    change Mᵀ y x = Mᵀ y w
    rw [hf x (mem_univ _),hf w (mem_univ _)]
    refine sum_congr rfl fun i hi => congrArg (f i * ·) ?_
    rw [transpose_apply,transpose_apply]
    apply mul_left_cancel₀ hw'
    rw [hw.1 i hi,hw.2.2,← hx.2.2,hx.1 i hi]
  obtain ⟨u,hu⟩ := majority q (fun _ => True) (fun y => M w y) (hm w)
  rw [prob_true] at hu
  exact ⟨P,fun y => True ∧ 0 < q y ∧ M w y = u,u,
    fun x y hx hy => (hrow x y hx hy.2.1).trans hy.2.2,
    lift_mass hp hP,lift_mass hq (le_trans (by norm_num) hu)⟩

/-- Large scale has the stronger lower bound `b < 64 L²`. Only the
dimension factor from the union bound enters the hypothesis on the budget. -/
theorem dichotomy (hm : ∀ x y, (M x y)^2 = 1)
    (hr : (M.rank : ℝ) ≤ R) (p₀ : Law X) (q₀ : Law Y) (hb : 1 ≤ b) (hk : b^4 ≤ K)
    (he : R * exp (-b) ≤ 1/2) :
    Large M p₀ q₀ (charge K R + 4) ∨
      ∃ (p : Law X) (q : Law Y) (V : Type) (_ : Fintype V)
          (s : X → V → ℝ) (t : Y → V → ℝ) (Θ : Mat V) (L : ℝ),
        Fintype.card V ≤ M.rank ∧ 1 ≤ L ∧ b < 64 * L^2 ∧ Θ.PosSemidef ∧ Θ.trace = 1 ∧
        Represents M p q L s t ∧ Matched p s Θ b ∧ Matched q t Θ b := by
  obtain ⟨p,q,V,_,s,t,Θ,L,hd,hL,_,hΘ,hT,hr',hp,hq,hs,ht⟩ :=
    stable_factorization hm hr p₀ q₀ hb hk
  rcases le_or_gt (64 * L^2) b with hl|hl
  · exact Or.inl (small_rectangle hm hs ht hr' hl (by linarith)
      ((mul_le_mul_of_nonneg_right hr (exp_pos _).le).trans he) hp hq)
  exact Or.inr ⟨p,q,V,inferInstance,s,t,Θ,L,hd,hL,hl,hΘ,hT,hr',hs,ht⟩

end LogRank.ScaleBalance
