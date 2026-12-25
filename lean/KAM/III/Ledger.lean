import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Paper III, verification of the exponents.

All five coordinates and all exponents use units of 10⁻⁵. Thus the bound
0.00958 is written as 958. The coordinates are arbitrary reals throughout.
The four branches of v and the two branches of q are kept explicit. -/

noncomputable section
namespace KAM.III.Ledger

structure Point where
  w : ℝ
  g : ℝ
  s : ℝ
  b : ℝ
  e : ℝ

/-- The expanded domain for one of the eight classes. -/
structure Box (a z d : ℝ) (x : Point) : Prop where
  w0 : 0 ≤ x.w
  w1 : x.w ≤ 958
  g0 : 0 ≤ x.g
  g1 : x.g ≤ x.w + 15
  s0 : a-5 ≤ x.s
  s1 : x.s ≤ z+5
  cut : x.w - 2*x.g - 1459 ≤ x.s
  b0 : d-x.w-20 ≤ x.b
  b1 : x.b ≤ d
  e0 : 0 ≤ x.e
  e1 : x.e ≤ 958

def Domain (x : Point) : Prop :=
  Box (-2500) (-1600) 14600 x ∨ Box (-1600) (-900) 11500 x ∨
  Box (-900) 0 8600 x ∨ Box 0 1000 7200 x ∨
  Box 1000 2000 6000 x ∨ Box 2000 3000 4500 x ∨
  Box 3000 4000 3000 x ∨ Box 4000 4850 1600 x

namespace Point
variable (x : Point)

def mu := x.b + x.e
def lo := 51457 + x.b
def hi := 51538 + x.b
def lam := x.s + 965 - x.w
def beta := (5 * (x.lo - x.w - 220) - x.lam) / 6
def chi := (x.beta + 50000 - x.mu) * 100 / 201
def grid := (x.lam + x.beta) / 5
def shift := x.w - x.g + 20
def m := 2 * x.shift + 10
def v₁ := 12050 + x.s + 1458 - x.w + 2*x.g
def v₂ := x.hi + x.s - x.beta + 2*x.shift + 35
def v₃ := x.hi + 3*x.s - 50000 + 4*x.shift + 35
def v := max (max 12050 x.v₁) (max x.v₂ x.v₃)
def q := max (26540 - x.v) (x.v + x.m)
def p := (x.beta + x.q) * 100 / 201

def drift := (3*x.s - x.v + x.beta - x.p - x.m) / 100000
def window := (x.lo + 3*x.s - x.v - x.m - x.p) / 100000
def variation := (36000 - x.mu + 2*x.s - x.v - x.m) / 100000
def cutoff := (50000 - x.chi - 4*x.shift) / 100000
def reserve := (x.beta + 2*x.s - x.v - x.m) / 100000

theorem beta_identity : x.beta + x.grid + 193 - x.lo = -x.w - 27 := by
  unfold grid beta
  ring

theorem v_identity :
    x.v + x.p = (100*x.beta + max (2654000 + 101*x.v) (301*x.v + 100*x.m)) / 201 := by
  unfold p q
  rcases le_total (26540 - x.v) (x.v + x.m) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith : 2654000 + 101*x.v ≤ 301*x.v + 100*x.m)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith : 301*x.v + 100*x.m ≤ 2654000 + 101*x.v)]
    ring

theorem v_upper {u : ℝ} (h₀ : 12050 ≤ u) (h₁ : x.v₁ ≤ u)
    (h₂ : x.v₂ ≤ u) (h₃ : x.v₃ ≤ u) : x.v ≤ u :=
  max_le (max_le h₀ h₁) (max_le h₂ h₃)

theorem vp_upper {u : ℝ}
    (h₁ : x.v ≤ (201*u - 100*x.beta - 2654000) / 101)
    (h₂ : x.v ≤ (201*u - 100*x.beta - 100*x.m) / 301) :
    x.v + x.p ≤ u := by
  rw [v_identity]
  have h : max (2654000 + 101*x.v) (301*x.v + 100*x.m) ≤ 201*u - 100*x.beta :=
    max_le (by linarith) (by linarith)
  linarith only [h]

end Point

structure Certificate (x : Point) : Prop where
  mu_lo : 622 ≤ x.mu
  mu_hi : x.mu ≤ 15558
  shift_lo : 5 ≤ x.shift
  shift_hi : x.shift ≤ 978
  beta_lo : 41600 < x.beta
  beta_hi : x.beta < 54900
  chi_lo : 44100 < x.chi
  chi_hi : x.chi < 45600
  grid_lo : 9100 < x.grid
  grid_hi : x.grid < 10900
  qhi : x.v ≤ 23616 - x.m
  phi : x.v ≤ 69545 - x.beta - x.m
  drift : x.v + x.p ≤ 3*x.s + x.beta - x.m - 100000*(316177/120600000)
  window : x.v + x.p ≤ x.lo + 3*x.s - x.m - 100000*(185463/1675000)
  variation : x.v ≤ 36000 - x.mu + 2*x.s - x.m - 100000*(817/25000)
  cutoff : 100000*(75419/10050000) ≤ 50000 - x.chi - 4*x.shift
  reserve : x.v ≤ x.beta + 2*x.s - x.m - 100000*(171097/600000)

structure Bounds (x : Point) : Prop where
  mu : 622 ≤ x.mu ∧ x.mu ≤ 15558
  shift : 5 ≤ x.shift ∧ x.shift ≤ 978
  beta : 41600 < x.beta ∧ x.beta < 54900
  chi : 44100 < x.chi ∧ x.chi < 45600
  grid : 9100 < x.grid ∧ x.grid < 10900
  v : 12050 ≤ x.v
  q : x.q ≤ 23616
  p : 27000 < x.p ∧ x.p < 34600
  drift : 316177/120600000 ≤ x.drift
  window : 185463/1675000 ≤ x.window
  variation : 817/25000 ≤ x.variation
  cutoff : 75419/10050000 ≤ x.cutoff
  reserve : 171097/600000 ≤ x.reserve

theorem Certificate.bounds {x : Point} (h : Certificate x) : Bounds x := by
  have hv : 12050 ≤ x.v := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨⟨h.mu_lo,h.mu_hi⟩,⟨h.shift_lo,h.shift_hi⟩,⟨h.beta_lo,h.beta_hi⟩,
    ⟨h.chi_lo,h.chi_hi⟩,⟨h.grid_lo,h.grid_hi⟩,hv,?_,?_,?_,?_,?_,?_,?_⟩
  · exact max_le (by linarith) (by linarith [h.qhi])
  · have hm : 0 ≤ x.m := by unfold Point.m; linarith [h.shift_lo]
    have hq : 13270 ≤ x.q := by
      have ha : 26540 - x.v ≤ x.q := le_max_left _ _
      have hb : x.v + x.m ≤ x.q := le_max_right _ _
      linarith
    have hq' : x.q ≤ 69545 - x.beta := max_le (by linarith [h.beta_hi]) (by linarith [h.phi])
    unfold Point.p
    constructor <;> linarith [h.beta_lo]
  · unfold Point.drift; linarith only [h.drift]
  · unfold Point.window; linarith only [h.window]
  · unfold Point.variation; linarith only [h.variation]
  · unfold Point.cutoff; linarith only [h.cutoff]
  · unfold Point.reserve; linarith only [h.reserve]

end KAM.III.Ledger
