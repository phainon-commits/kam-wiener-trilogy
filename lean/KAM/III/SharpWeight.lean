import KAM.III.SharpScore

/-! A single bound for the weighted mass and the nonzero residue error on both sides of the central cutoff. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def massCost (A : ℝ) := A*(2+2^r)+distantCost

def spillCost := nearPrice+distantCost

theorem massCost_nn (ha : 0 ≤ A) : 0 ≤ massCost A :=
  add_nonneg (by positivity) distantCost_pos.le

theorem spillCost_pos : 0 < spillCost := add_pos nearPrice_pos distantCost_pos

theorem weighted_mass (h : SparsePairs hw) (j : ℕ) {S : ℝ}
    (hN : N < L) (hQ : 8*L < h.Q j) (ha : 0 ≤ A)
    (hm : S ≤ rowBudget (h.P j) L)
    (hc : (L:ℝ) ≤ lStar (h.P j) →
      S ≤ 1+A*(1+(L:ℝ)/kStar (h.P j))*(h.P j:ℝ)^(-c₀)) :
    let G := gain r (h.P j) (h.Q j) L
    let Z := h.secondProfile j ((N:ℝ)+1)
    let e := (h.P j:ℝ)^(-c₀)
    G ≤ Z ∧ G*S ≤ Z*(1+massCost A*e) ∧
      G*((L:ℝ)/(h.Q j)*rowBudget (h.P j) L) ≤ Z*(spillCost*e) := by
  let G := gain r (h.P j) (h.Q j) L
  let Z := h.secondProfile j ((N:ℝ)+1)
  let e := (h.P j:ℝ)^(-c₀)
  have hp := Nat.zero_lt_of_lt hN
  have hk : (N:ℝ)+1 ≤ L := by exact_mod_cast hN
  have hg : 0 ≤ G := by unfold G gain; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have hgz : G ≤ Z := (gain_mono (first_pos N) hk (by norm_num [r]) (h.P j) (h.Q j)).trans
    (le_max_right _ _)
  have hz := hg.trans hgz
  have hd := distantCost_pos
  have hn := nearPrice_pos
  refine ⟨hgz,?_⟩
  rcases le_total (L:ℝ) (lStar (h.P j)) with hl|hl
  · constructor
    · refine (mul_le_mul_of_nonneg_left (hc hl) hg).trans
        ((score_with_error h j (first_pos N) hk ha).trans ?_)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hd.le) he)) hz
    · exact mul_le_mul hgz ((small_spill h j hl).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) he))
        (mul_nonneg (by positivity) (rowBudget_pos _ _).le) hz
  have hb : G*rowBudget (h.P j) L ≤ Z*(distantCost*e) := by
    apply (far_packet h j hl).trans
    have hy : (h.Q j:ℝ)^(2-r) ≤ Z := le_max_left _ _
    rw [mul_comm distantCost, mul_assoc]
    exact mul_le_mul_of_nonneg_right hy (mul_nonneg hd.le he)
  have hx : (L:ℝ)/(h.Q j) ≤ 1 :=
    (div_le_one₀ (Nat.cast_pos.mpr (SparsePairs.den_pos hw _))).mpr
      (Nat.cast_le.mpr (by omega))
  constructor
  · exact (mul_le_mul_of_nonneg_left hm hg).trans (hb.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (by positivity : 0 ≤ A*(2+2^r))) he).trans (le_add_of_nonneg_left zero_le_one)) hz))
  · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (rowBudget_pos _ _).le hx) hg).trans
      (hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hn.le) he) hz))

end KAM.III.Sharp
