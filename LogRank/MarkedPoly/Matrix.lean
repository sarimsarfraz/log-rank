module

public import LogRank.MarkedPoly.Joint
public import LogRank.MarkedPoly.Localization
public import LogRank.MarkedPoly.Assemble
public import LogRank.SolvableSquare.Remainder

/-!
# Matrix tests for the marked polynomial
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {I : Type} [Fintype I] [DecidableEq I]
  {μ : Law (Key P)} {K L : ℝ} {d D : ℕ} {u : Key P → G → ℂ}

open MonoidRows

variable {B : Key P → Finset (Key P × Key P)}
  {book : Finset (I × Key P) → Finset (Key P)}
  {ready : MarkedRows.Record I (Key P) → Prop}
  {localData : MarkedRows.Record I (Key P) → LocalData P I}

namespace MatrixRows

open SolvableSquare (remainder total_pair)

variable (E : Scene μ K L D book)

/-- The common row is computed before the pair is redrawn. -/
def current (t : Pair I (Key P)) : LocalData P I :=
  ⟨t.1,remainder E.j E.k t.2,E.positions t⟩

def single (u : Key P → G → ℂ) (data : MarkedRows.Record I (Key P) → LocalData P I)
    (r : MarkedRows.Record I (Key P)) : Probes I G → ℂ :=
  (data r).eval (u r.1)

def joint (u : Key P → G → ℂ) (t : Pair I (Key P)) (l : Key P × Key P) : Probes I G → ℂ :=
  (current E t).mixed (u l.1*u l.2)

theorem sum_eq {t : Pair I (Key P)} (ht : 0 < draw μ I t) :
    E.sum t + (current E t).w = ∑ i, (current E t).X i :=
  (total_pair E.balance.distinct t.2).symm.trans ((coupling μ I).same t ht).symm

theorem fixed (u : Key P → G → ℂ) : Fixed E.j E.k (joint E u) := by
  intro x y y' he hs
  have hw : remainder E.j E.k y = remainder E.j E.k y' := sum_congr rfl fun i hi =>
    he i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
  have he' : current E (x,y) = current E (x,y') := by
    simp only [current,Scene.positions,Scene.sum,hs,hw]
  unfold joint
  rw [he']

theorem cancellation (hu : ∀ a, Coeff (charVal a) (u a)) (hB : Book μ u D L B) :
    (draw μ I).E (fun t => energy (∑ l ∈ B (E.sum t), (√(weight μ l):ℂ) • joint E u t l)) ≤
      exp (-20*(D:ℝ)) := by
  have hb := hB.total_bound
  rw [← score_law μ E.balance.distinct,E_push] at hb
  refine le_trans ?_ (hb.trans (exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) D])))
  exact E_mono _ fun t ht => hB.mixed_bound (current E t) (E.sum t) hu (sum_eq E ht)

theorem single_orth (hu : ∀ a, Coeff (charVal a) (u a))
    (hl : Localization μ u K D book ready localData)
    (r : MarkedRows.Record I (Key P)) (hr : ready r)
    (s : MarkedRows.Record I (Key P)) (hs : ready s) (hne : r.1 ≠ s.1) :
    ip (single u localData r) (single u localData s) = 0 := by
  have hv (p) (hp : ready p) : p.1 ≠ bad := by
    have hd := (hl.sound p hp).2.2
    exact valid_left (b := (localData p).w) (by rw [hd.add]; exact hd.total)
  exact ip_pair_swap _ _ fun ω => ip_key_orth (hv r hr) (hv s hs) hne
    ((localData r).coeff (hu _) ω) ((localData s).coeff (hu _) ω)

theorem product_bound (hu : ∀ a, Coeff (charVal a) (u a))
    (hn : ∀ a, 0 < μ a → size (u a) = 1)
    (hl : Localization μ u K D book ready localData)
    (r : MarkedRows.Record I (Key P)) (hr : ready r)
    (s : MarkedRows.Record I (Key P)) (hs : ready s) :
    energy (single u localData r * single u localData s) ≤ (4:ℝ)^D := by
  have hf (p) (hp : ready p) := (localData p).fourth (hl.sound p hp).2.2
    (hu p.1) (hn p.1 (hl.sound p hp).2.1)
  exact energy_mul_bound _ _ (hf r hr) (hf s hs)

theorem cross (hu : ∀ a, Coeff (charVal a) (u a)) (hB : Book μ u D L B)
    (localData : MarkedRows.Record I (Key P) → LocalData P I)
    (p q : RecPair (Key P) (I × Key P)) (hp : labels p ∈ B (level p))
    (hq : labels q ∈ B (level q)) (hne : level p ≠ level q) :
    ip (single u localData p.1 * single u localData p.2)
      (single u localData q.1 * single u localData q.2) = 0 := by
  have hv := (hB.good _ _ hp).2.1
  have hw := (hB.good _ _ hq).2.1
  exact ip_pair_swap _ _ fun ω => ip_key_orth hv hw hne
    (pair_coeff (a := p.1.1) (b := p.2.1) hv ((localData p.1).coeff (hu _) ω)
      ((localData p.2).coeff (hu _) ω))
    (pair_coeff (a := q.1.1) (b := q.2.1) hw ((localData q.1).coeff (hu _) ω)
      ((localData q.2).coeff (hu _) ω))

end MatrixRows

end LogRank.MarkedPoly
