module
public import LogRank.Closure.Piece
public import LogRank.Fusion

/-! Applying the finite recombination estimate with uniform thresholds. -/
@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset
namespace LogRank.Closure

variable {X : Model} {I : Type}
variable {E F : Event X I} {g h a b a' b' : Label X I} {J K : Finset I}

def Apart (E : Event X I) (g h a b : Label X I) : Prop :=
  ∀ᶠ i in U, ∀ x, E i x →
    1 ≤ ‖X.σ i (g i x) * X.σ i (h i x) - X.σ i (a i x) * X.σ i (b i x)‖

lemma Apart.shrink (hs : Apart E g h a b) (hf : Refines F E) : Apart F g h a b := by
  filter_upwards [hs, hf] with i hi hsub x hx
  exact hi x (hsub x hx)

lemma Apart.change (hs : Apart E g h a b) (ha : Agrees E a a') (hb : Agrees E b b') :
    Apart E g h a' b' := by
  filter_upwards [hs,ha,hb] with i hs ha hb x hx
  simpa only [ha x hx, hb x hx] using hs x hx

variable [Fintype I] [DecidableEq I]

private lemma swap_late (X : Model) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, Swap (X.p i) (X.σ i) (X.atIndex i).W ε := by
  filter_upwards [eventually_small_error hε] with i hi
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (X.atIndex i).swap
  exact ⟨h₁,h₂,h₃,h₄.trans (by gcongr),h₅⟩

lemma change_pair [Nonempty I] (he : Large E) (hg : Valid E g) (hh : Valid E h)
    (hj : OnCoords g J) (hk : OnCoords h K) (hd : Disjoint J K) :
    ∃ (F : Event X I) (a b : Label X I), Large F ∧ Refines F E ∧
      Valid F a ∧ Valid F b ∧ Agrees F (g+h) (a+b) ∧ Apart F g h a b := by
  obtain ⟨c,hc,hc₁,hE⟩ := he
  obtain ⟨m,C,hC,hg⟩ := hg
  obtain ⟨n,D,_,hh⟩ := hh
  have h₁ := cert_mono hg (le_max_left C D)
  have h₂ := cert_mono hh (le_max_right C D)
  obtain ⟨ε,hε,hf⟩ := fusion_theorem _ _ (hC.trans (le_max_left C D)) hc hc₁
  have hp := Fintype.card_pos (α := I)
  obtain ⟨K₀,R,hR,hlist⟩ := broad_theorem X.d X.hd
    (2 * Fintype.card I + m + n) (by omega) ε hε
  obtain ⟨c',D',hc',hD',hf'⟩ := hf R hR
  let M := Fintype.card I + m + n
  have hw : ∀ᶠ i in U, ∃ (F : Input X I i → Prop) (a b : Input X I i → X.A i),
      c' ≤ mass (X.p i) F ∧ (∀ x, F x → E i x ∧ g i x + h i x = a x + b x ∧
        1 ≤ ‖X.σ i (g i x) * X.σ i (h i x) - X.σ i (a x) * X.σ i (b x)‖) ∧
      Cert (X.p i) F a M D' ∧ Cert (X.p i) F b M D' := by
    filter_upwards [h₁,h₂,hE,hj,hk,swap_late X hε,eventually_large_K X K₀]
      with i h₁ h₂ hE hj hk hw hK
    let s := X.atIndex i
    have hl := hlist _ hK.le _ _ _ s.law s.supp s.size s.flat
    exact hf' _ _ _ _ _ _ _ _ _ _ _ _ s.law hw hl hE h₁ h₂ hj hk hd
  obtain ⟨F,hw⟩ := late_choice hw
  obtain ⟨a,hw⟩ := late_choice hw
  obtain ⟨b,hw⟩ := late_choice hw
  refine ⟨F,a,b,large_of_bound hc' (hw.mono fun _ hi => hi.1), ?_, ?_, ?_, ?_, ?_⟩
  · exact hw.mono fun _ hi x hx => (hi.2.1 x hx).1
  · exact ⟨M,D',hD',hw.mono fun _ hi => hi.2.2.1⟩
  · exact ⟨M,D',hD',hw.mono fun _ hi => hi.2.2.2⟩
  · exact hw.mono fun _ hi x hx => (hi.2.1 x hx).2.1
  · exact hw.mono fun _ hi x hx => (hi.2.1 x hx).2.2

end LogRank.Closure
