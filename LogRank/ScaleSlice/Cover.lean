module
public import LogRank.ScaleSlice.Response

/-! A short list of tests controls all slices, including those away from the support. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSlice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleSigns

variable {X I J S : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype S]
  {μ ν : Law X} {u : X → J → ℝ} {v : X → I → ℝ} {F : S → Matrix I J ℝ}
  {a K D B R c b p T : ℝ} {n L : ℕ}

def Violates (F : S → Matrix I J ℝ) (u : J → ℝ) :=
  vnorm u ≤ 1 ∧ ∃ v, vnorm v ≤ 1 ∧ 8 < vnorm (block F u v)

lemma nearby {M : Matrix I J ℝ} {x y : J → ℝ}
    (h : Op M R) (hy : R * vnorm (y-x) ≤ 1) :
    vnorm (M *ᵥ y) ≤ vnorm (M *ᵥ x) + 1 := by
  have ht := add_le_add le_rfl ((h.apply _).trans hy) (a := vnorm (M *ᵥ x))
  simpa only [Matrix.mulVec_sub,add_sub_cancel] using
    (vnorm_add _ _).trans ht

theorem Setting.cover (h : Setting F K a B D R T L) (g : Regularization L) :
    ∃ P : Finset (S → ℝ), (P.card:ℝ) ≤ exp (K^(9*a)) ∧ (∀ z ∈ P, vnorm z ≤ 1) ∧
      ∀ y, vnorm y ≤ 1 → (∀ z ∈ P, vnorm (combine F z *ᵥ y) ≤ 4) →
        ∀ t, vnorm t ≤ 1 → vnorm (block F y t) ≤ 8 := by
  have hr : 0 < R := by linarith [h.size]
  have ha := h.room.pos
  have he : Room K (9*a) B :=
    ⟨h.room.two,by positivity,h.room.four,
      (one_div_le_one_div_of_le ha (by linarith)).trans h.room.inv,h.room.ample⟩
  obtain ⟨Z,_,w,hcard,hw,hn⟩ := net hr (Violates F) (fun _ hh => hh.1)
  choose t ht hlarge using fun i => (hw i).2
  let p := exp (-(K^(3*a)))
  have hd : Responds (fun z => vnorm z ≤ 1)
      (fun i z => 5 < vnorm (combine F z *ᵥ w i)) p := by
    intro A hA
    exact h.response (μ := Law.uniform A) (u := fun i => w i.val) (v := fun i => t i.val)
      g (fun i _ => (hw _).1) (fun i _ => ht _) (fun i _ => (hlarge _).le)
  have hs : ((univ : Finset Z).card:ℝ) < exp ((⌊exp (K^(9*a))⌋₊:ℝ) * p) := by
    rw [card_univ]
    apply lt_of_le_of_lt (Nat.cast_le.mpr hcard)
    rw [Nat.cast_pow]
    simpa only [show 9*a/3 = 3*a by ring] using he.grid h.one h.dim h.size h.log_le h.dom
  obtain ⟨P,hP,hz,hit⟩ := hitting hd _ _ hs
  refine ⟨P,(Nat.cast_le.mpr hP).trans (Nat.floor_le (exp_pos _).le),hz,?_⟩
  intro y hy hp v hv
  by_contra! hh
  obtain ⟨i,hi⟩ := hn y ⟨hy,v,hv,hh⟩
  obtain ⟨z,hm,hl⟩ := hit i (mem_univ _)
  linarith only [hl,nearby (h.bounded z (hz z hm)) hi,hp z hm]

end LogRank.ScaleSlice
