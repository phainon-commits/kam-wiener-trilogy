import KAM.Supplement.Defs

/-! The exact integer budget, including the value infinity. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


/-- The two counting conventions in the logarithmic threshold. -/
inductive CountRange where
  | all
  | low
  deriving DecidableEq

/-- Minimax error and direct truncation error. -/
inductive Loss where
  | J
  | B
  deriving DecidableEq

def measureError (l : Loss) (ω : ℝ) (P Q : ℕ) (ok : X → Prop) : ℝ :=
  match l with
  | .J => riskJ ω P Q ok
  | .B => riskB ω P Q ok

def counted (a : CountRange) (P m n : ℕ) (G : X) : Prop :=
  early P m G ∧ match a with
    | .all => Sparse n G
    | .low => low P n G

def countedError (l : Loss) (a : CountRange) (ω : ℝ) (P Q m n : ℕ) : ℝ :=
  measureError l ω P Q (counted a P m n)

/-- The infimum is a minimum whenever the threshold is reachable. -/
def countMin (f : ℕ → ℝ) (z : ℝ) : WithTop ℕ :=
  if h : ∃ n : ℕ, z ≤ f n then (Nat.find h : ℕ) else ⊤

def nu (l : Loss) (a : CountRange) (ω : ℝ) (P Q m : ℕ) (z : ℝ) : WithTop ℕ :=
  countMin (countedError l a ω P Q m) z

/-- Finite and bounded on both sides by explicitly quantified logarithmic multiples. -/
def logBounds (P : ℕ) (v : WithTop ℕ) (c C : ℝ) : Prop :=
  ∃ n : ℕ, v = ↑n ∧ c*log P ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*log P

theorem countMin_infinite {f : ℕ → ℝ} {z : ℝ} :
    countMin f z = ⊤ ↔ ∀ n : ℕ, f n < z := by
  unfold countMin
  split
  · rename_i h
    obtain ⟨n,hn⟩ := h
    exact iff_of_false (WithTop.coe_ne_top) (fun hall => not_lt.mpr hn (hall n))
  · rename_i h
    exact iff_of_true rfl (fun n => lt_of_not_ge fun hn => h ⟨n,hn⟩)

theorem countMin_spec {f : ℕ → ℝ} {n : ℕ} {z : ℝ} :
    countMin f z = (n:WithTop ℕ) ↔ z ≤ f n ∧ ∀ k, k < n → f k < z := by
  unfold countMin
  split
  · rename_i h
    constructor
    · intro hh
      have he : Nat.find h = n := WithTop.coe_injective hh
      subst n
      exact ⟨Nat.find_spec h,fun k hk => lt_of_not_ge (Nat.find_min h hk)⟩
    · rintro ⟨hn,hs⟩
      exact congrArg (fun n : ℕ => (n:WithTop ℕ)) (le_antisymm (Nat.find_min' h hn)
        (le_of_not_gt fun hi => (hs _ hi).not_ge (Nat.find_spec h)))
  · rename_i h
    exact iff_of_false (Ne.symm WithTop.coe_ne_top) (fun hn => h ⟨n,hn.1⟩)

theorem countMin_log {f : ℕ → ℝ} {z c C : ℝ} (hp : 1 ≤ log P)
    (hl : ∀ n : ℕ, n ≤ ⌊c*log P⌋₊ → f n < z)
    (hu : z ≤ f ⌈C*log P⌉₊) (hC : 0 ≤ C) :
    logBounds P (countMin f z) c (C+1) := by
  have h : ∃ n, z ≤ f n := ⟨_,hu⟩
  refine ⟨Nat.find h,by rw [countMin,dif_pos h],?_,?_⟩
  · have hn : ⌊c*log P⌋₊ < Nat.find h :=
      lt_of_not_ge fun hle => (hl _ hle).not_ge (Nat.find_spec h)
    exact (Nat.lt_of_floor_lt hn).le
  · have he := Nat.ceil_lt_add_one (mul_nonneg hC (zero_le_one.trans hp))
    have hn := Nat.cast_le (α:=ℝ) |>.mpr (Nat.find_min' h hu)
    linarith

end KAM.Supplement
