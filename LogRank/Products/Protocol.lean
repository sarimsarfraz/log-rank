module

public import LogRank.Products.Rank
public import LogRank.Trees

/-! Communication overhead for choosing cover indices and private factorizations. -/
@[expose] public section
noncomputable section
open scoped Classical
namespace LogRank

variable {X Y : Type}

lemma Protocol.mono {f : X → Y → Bool} {k n : ℕ} (h : Protocol f k) (hk : k ≤ n) :
    Protocol f n := by
  induction h generalizing n with
  | leaf c _ => exact .leaf c _
  | alice q F a _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .alice q F n fun i => ih i (by omega)
  | bob q F a _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .bob q F n fun i => ih i (by omega)

/-- Alice communicates the index of a branch with a fixed-length binary code. -/
lemma Protocol.select {t n : ℕ} (idx : X → Fin t) (F : Fin t → X → Y → Bool)
    (h : ∀ i, Protocol (F i) n) :
    Protocol (fun x y => F (idx x) x y) (n + Nat.clog 2 t) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    rw [show (fun x y => F (idx x) x y) = (fun _ _ => false) from
      funext fun x => isEmptyElim x]
    exact .leaf false _
  | inr hX =>
    have : Nonempty (Fin t) := hX.map idx
    have hcard : Fintype.card (Fin t) ≤ Fintype.card (Fin (Nat.clog 2 t) → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
      exact Nat.le_pow_clog (by decide) _
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    simpa only [Function.comp_apply, Function.leftInverse_invFun e.injective _] using
      Protocol.send (e ∘ idx) (fun s => F (Function.invFun e s)) (fun _ => h _)

namespace Products

variable {G : Type} [Group G] {l m : ℕ}

def value {n : ℕ} (H : Fin n → Subgroup G) (h : ∀ j, H j) : G :=
  (List.ofFn fun j => (h j : G)).prod

lemma factorize {t : ℕ} {n : Fin t → ℕ} {u : Fin t → G}
    {H : ∀ i, Fin (n i) → Subgroup G} {a : X → G}
    (h : ∀ x, ∃ i, ∃ v : ∀ j, H i j, a x = u i * value (H i) v) :
    ∃ (idx : X → Fin t) (A : ∀ i, X → ∀ j, H i j),
      ∀ x, a x = u (idx x) * value (H (idx x)) (A (idx x) x) := by
  let A (i : Fin t) (x : X) :=
    if hv : ∃ v : ∀ j, H i j, a x = u i * value (H i) v then hv.choose else 1
  choose idx hidx using h
  refine ⟨idx, A, fun x => ?_⟩
  simpa only [A, dite_eq_left (hidx x)] using (hidx x).choose_spec

/-- Stability under finite direct products. The nullary product is allowed. -/
structure ProductClosed (P : GroupProperty) : Prop where
  pi : ∀ (n : ℕ) (T : Fin n → Type) [∀ i, Group (T i)] [∀ i, Fintype (T i)],
    (∀ i, P (T i)) → P (∀ i, T i)
  prod : ∀ (U V : Type) [Group U] [Fintype U] [Group V] [Fintype V],
    P U → P V → P (U × V)

variable [Fintype G]

lemma pullback_bound {P : GroupProperty} {ε C : ℝ} {d : ℕ} (hε : 0 < ε) (hC : 0 < C)
    (hd : 0 < d)
    (h : ∀ (T : Type) [Group T] [Fintype T], P T → ∀ F : T → Bool,
      ∃ k : ℕ, Protocol (fun x y => F (x * y)) k ∧
        (k : ℝ) ≤ C * ((productMatrix F).rank : ℝ) ^ (ε / d))
    {T : Type} [Group T] [Fintype T] (hT : P T)
    (f : G → Bool) (u v : G) (A : Fin l → T →* G) (B : Fin m → T →* G)
    (hlm : 2 * (l + m) ≤ d) :
    Protocol (fun x y => pullback f u v A B (x * y))
      ⌊C * ((productMatrix f).rank : ℝ) ^ ε⌋₊ := by
  obtain ⟨k, hk, hcost⟩ := h T hT (pullback f u v A B)
  apply hk.mono
  apply Nat.le_floor
  refine hcost.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have hr := (rank_pullback f u v A B).trans (Nat.pow_le_pow_right (rank_pos f) hlm)
  calc
    _ ≤ (((productMatrix f).rank : ℝ) ^ d) ^ (ε / (d : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ (by positivity)]

lemma branch {P : GroupProperty} {ε C : ℝ} {d : ℕ} (hε : 0 < ε) (hC : 0 < C)
    (hd : 0 < d) (closed : ProductClosed P)
    (h : ∀ (T : Type) [Group T] [Fintype T], P T → ∀ F : T → Bool,
      ∃ k : ℕ, Protocol (fun x y => F (x * y)) k ∧
        (k : ℝ) ≤ C * ((productMatrix F).rank : ℝ) ^ (ε / d))
    (f : G → Bool) (u v : G) (H : Fin l → Subgroup G) (K : Fin m → Subgroup G)
    (hH : ∀ i, P (H i)) (hK : ∀ i, P (K i)) (hlm : 2 * (l + m) ≤ d) :
    Protocol (fun x y => f (u * value H x * (v * value K y)))
      ⌊C * ((productMatrix f).rank : ℝ) ^ ε⌋₊ := by
  let T := (∀ i, H i) × (∀ j, K j)
  have hT : P T := closed.prod _ _
    (closed.pi _ (fun i => H i) hH) (closed.pi _ (fun j => K j) hK)
  let A (i : Fin l) : T →* G :=
    (H i).subtype.comp ((Pi.evalMonoidHom (fun i => H i) i).comp
      (MonoidHom.fst _ _))
  let B (j : Fin m) : T →* G :=
    (K j).subtype.comp ((Pi.evalMonoidHom (fun j => K j) j).comp
      (MonoidHom.snd _ _))
  have hp := pullback_bound hε hC hd h hT f u v A B hlm
  have hxy (x : ∀ i, H i) (y : ∀ j, K j) :
      (x, (1 : ∀ j, K j)) * ((1 : ∀ i, H i), y) = (x, y) := by
    simp
  have hF (x : ∀ i, H i) (y : ∀ j, K j) :
      pullback f u v A B (x, y) = f (u * value H x * (v * value K y)) := rfl
  simpa only [hxy, hF] using hp.precomp (fun x => (x, 1)) (fun y => (1, y))

end Products
end LogRank
