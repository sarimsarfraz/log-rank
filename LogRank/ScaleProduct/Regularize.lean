module

public import LogRank.ScaleProduct.Replace

/-!
# One regularization for the high slots and the whole low product
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {X I J H : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype H]
  {U : I → Type} [∀ i, Fintype (U i)] {W : J → Type} [∀ j, Fintype (W j)]
  {μ : Law X} {K D : ℝ} {L : ℕ}

/-- Apply the real regularization to both real coordinates of each field. -/
lemma regularize_complex (reg : Regularization L) (hK : 2 ≤ K) (hD : 1 ≤ D)
    (hlog : (2 + log (2 + (Fintype.card I : ℝ)*2) + log (2*D) + 1/(base/8-rate))^L ≤ log K)
    (hd : ∀ i, (Fintype.card (U i):ℝ) ≤ K^D) (μ : Law X) (f : ∀ i, X → U i → ℂ)
    (hf : ∀ i x, 0 < μ x → cnorm (f i x) ≤ 1) :
    ∃ ν : Law X, Change μ ν (K^(base/8)) ∧ ∀ i, Controlled ν K (f i) := by
  let v (p : I × Bool) (x : X) : U p.1 → ℝ :=
    if p.2 then reVec (f p.1 x) else imVec (f p.1 x)
  have hv (p : I × Bool) (x : X) (hx : 0 < μ x) : vnorm (v p x) ≤ 2 := by
    have hh := (hf p.1 x hx).trans (by norm_num : (1:ℝ) ≤ 2)
    unfold v
    split
    · exact (part_bound _).1.trans hh
    exact (part_bound _).2.trans hh
  obtain ⟨ν,hν,_,_,h⟩ := reg (I := I × Bool) (V := fun p => U p.1) (a := rate) (b := base/8)
    hK hD rate_pos (by norm_num [rate,base]) (by norm_num [base])
    (by simpa only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] using hlog)
    (fun p => hd p.1) μ v hv
  refine ⟨ν,hν,fun i => ⟨fun x hx => hf i x (hν.ac x hx),?_,?_⟩⟩
  · exact h (i,true)
  exact h (i,false)

/-- Slot `none` is the full low product. -/
def augmented (W : J → Type) (H : Type) : Option J → Type
  | none => H
  | some j => W j

def augField (w : X → ∀ j, W j → ℂ) (s : X → H → ℂ) :
    (i : Option J) → X → augmented W H i → ℂ
  | none => s
  | some j => fun x => w x j

abbrev augFinite (W : J → Type) [∀ j, Fintype (W j)] (H : Type) [Fintype H] :
    (i : Option J) → Fintype (augmented W H i)
  | none => inferInstanceAs (Fintype H)
  | some j => inferInstanceAs (Fintype (W j))

attribute [local instance] augFinite

omit [Fintype J] [Fintype H] [∀ j, Fintype (W j)] in
lemma augInject (p : (∀ j, W j) × H) (i : Option J) :
    ∃ f : augmented W H i → (∀ j, W j) × H, Function.Injective f := by
  cases i with
  | none => exact ⟨fun x => (p.1,x),fun _ _ h => congrArg Prod.snd h⟩
  | some j =>
    change ∃ f : W j → (∀ j, W j) × H, Function.Injective f
    refine ⟨fun x => (Function.update p.1 j x,p.2),?_⟩
    intro x y h
    have hh : Function.update p.1 j (x : W j) j = Function.update p.1 j (y : W j) j :=
      congrArg (fun z : (∀ j, W j) × H => z.1 j) h
    rwa [Function.update_self,Function.update_self] at hh

lemma regularize_fields (reg : Regularization L) (hK : 2 ≤ K) (hD : 1 ≤ D)
    (hlog : (2 + log (2 + ((Fintype.card J : ℝ)+1)*2) + log (2*D) + 1/(base/8-rate))^L ≤ log K)
    (hne : Nonempty ((∀ j, W j) × H)) (hd : (Fintype.card ((∀ j, W j) × H):ℝ) ≤ K^D)
    (μ : Law X) (w : X → ∀ j, W j → ℂ) (s : X → H → ℂ)
    (hf : ∀ x, 0 < μ x → (∀ j, cnorm (w x j) ≤ 1) ∧ cnorm (s x) ≤ 1) :
    ∃ ν : Law X, Change μ ν (K^(base/8)) ∧
      (∀ j, Controlled ν K (fun x => w x j)) ∧ Controlled ν K s := by
  have hu (i : Option J) : (Fintype.card (augmented W H i):ℝ) ≤ K^D := by
    obtain ⟨p⟩ := hne
    obtain ⟨f,hf⟩ := augInject p i
    exact (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hf)).trans hd
  have hv (i : Option J) (x : X) (hx : 0 < μ x) : cnorm (augField w s i x) ≤ 1 := by
    cases i with
    | none => exact (hf x hx).2
    | some j => exact (hf x hx).1 j
  obtain ⟨ν,hν,h⟩ := regularize_complex reg hK hD
    (by rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]; exact hlog) hu μ (augField w s) hv
  exact ⟨ν,hν,fun j => h (some j),h none⟩

end LogRank.ScaleProduct
