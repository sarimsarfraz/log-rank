module
public import LogRank.ScaleModel.Response
public import LogRank.ScaleModel.Correction

/-! Dictionaries of polynomial expressions and mixtures that remain in this class. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


/-- Common size bounds for a family of atom tests. -/
structure Allowance where
  q : ℕ
  d : ℝ
  e : ℝ
  P : ℝ
  S : ℝ
  hd : 1 ≤ d
  he : 1 ≤ e
  hP : 1 ≤ P
  hS : 1 ≤ S

variable {X V H : Type} [Fintype X] [Fintype V] [Fintype H]
  {μ ν : Law X} {f g z : X → V → ℝ} {D N P S d e L R c ε : ℝ} {n : ℕ}
namespace Allowance
variable (a : Allowance)

def term (μ : Law X) (f : X → V → ℝ) : Prop :=
  Expressed μ a.q f a.d a.e a.P a.S

lemma admit_term (h : Expressed μ a.q f d e P S)
    (hd : d ≤ a.d) (he : e ≤ a.e) (hp : P ≤ a.P) (hs : 0 ≤ S) (hs' : S ≤ a.S) :
    a.term μ f :=
  h.mono hd he hp hs hs'

lemma admit_linear {A : Matrix V H ℝ} {y : X → H → ℝ}
    (ha : Op A P) (hy : Bdd μ y 1) (hd : 2 ≤ a.d) (he : (Fintype.card H:ℝ) ≤ a.e)
    (hp : padFactor a.q*P ≤ a.P) (hs : 2 ≤ a.S) :
    a.term μ (fun x => A *ᵥ y x) := by
  have ht := (Expressed.linear ha hy (le_rfl : (1:ℝ) ≤ 1) he 1).pad le_rfl
    (Nat.zero_le a.q)
  exact a.admit_term ht (by linarith) le_rfl hp (by norm_num) (by linarith)

def dict (X V : Type) [Fintype X] [Fintype V] (D : ℝ) (hD : 0 ≤ D) : Dictionary X V D where
  atom μ f := a.term μ f ∧ Bdd μ f D
  bound := fun h => h.2
  restrict := fun hc h => ⟨Expressed.shift h.1 hc,h.2.shift hc⟩
  zero μ := ⟨Expressed.zero μ a.q V (zero_le_one.trans a.hd) (zero_le_one.trans a.he)
    (zero_le_one.trans a.hP) (zero_le_one.trans a.hS),fun x _ => by simpa using hD⟩

abbrev full (X V : Type) [Fintype X] [Fintype V] := a.dict X V a.P (zero_le_one.trans a.hP)
abbrev unit (X V : Type) [Fintype X] [Fintype V] := a.dict X V 1 zero_le_one

lemma full_iff : (a.full X V).atom μ f ↔ a.term μ f :=
  ⟨fun h => h.1,fun h => ⟨h,Expressed.bdd h⟩⟩

lemma contractive {hD : 0 ≤ D} : (a.dict X V D hD).Contractive := by
  intro μ f h A ha
  exact ⟨Expressed.contract h.1 ha,fun x hx => (vnorm_small ha _).trans (h.2 x hx)⟩

lemma aggregate {hD : 0 ≤ D} (h : (a.dict X V D hD).Mix μ L n f)
    (hl : 0 < L) (hn : 1 ≤ N) (hn' : (n:ℝ) ≤ N) :
    Expressed μ a.q f (N*a.d) (N*a.e) (L*a.P) (a.S*N) := by
  obtain ⟨k,hk,w,g,hw,hw',hg,he⟩ := h
  have hh := Expressed.weighted (f := g) (zero_le_one.trans a.hd)
    (zero_le_one.trans a.he) (zero_le_one.trans a.hP) (zero_le_one.trans a.hS) hl hn
    (by rw [Fintype.card_fin]; exact (Nat.cast_le.mpr hk).trans hn') hw hw'
    (fun i => (hg i).1)
  exact hh.congr fun x _ => he x

/-- The residual is tested on a family over every permitted new support. -/
def Orthogonal (μ : Law X) (z : X → V → ℝ) (c ε : ℝ) : Prop :=
  ∀ ν : Law X, Shift μ ν c → ∀ f, (a.unit X V).atom ν f →
    |ν.E (fun x => z x ⬝ᵥ f x)| ≤ ε

variable {a}

lemma Orthogonal.shift {b r : ℝ} (h : a.Orthogonal μ z c ε) (hn : Shift μ ν b)
    (hc : b+r ≤ c) : a.Orthogonal ν z r ε :=
  fun ρ hρ => h ρ (hn.step hρ hc)

lemma Orthogonal.test (h : a.Orthogonal μ z c ε) (hn : Shift μ ν c)
    (he : Expressed ν a.q f a.d a.e (R*a.P) a.S)
    (hf : Bdd ν f R) (hr : 0 < R) :
    |ν.E (fun x => z x ⬝ᵥ f x)| ≤ R * ε := by
  have ht : a.term ν (R⁻¹ • f) := by
    unfold term
    simpa only [abs_of_pos (inv_pos.mpr hr), inv_mul_cancel_left₀ hr.ne'] using he.smul R⁻¹
  have hb : Bdd ν (R⁻¹ • f) 1 := by
    simpa only [abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne'] using hf.smul R⁻¹
  have hh := h ν hn _ ⟨ht,hb⟩
  simp only [Pi.smul_apply,dotProduct_smul,smul_eq_mul,Law.E_mul_left,
    abs_mul,abs_of_pos (inv_pos.mpr hr)] at hh
  exact (inv_mul_le_iff₀ hr).mp hh

end Allowance

lemma count_ge (D L ε : ℝ) : 1 ≤ (Dictionary.count D L ε:ℝ) := by
  exact_mod_cast Nat.succ_pos _

end LogRank.ScaleModel
