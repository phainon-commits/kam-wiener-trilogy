import KAM.III.CellCover
import KAM.III.RationalSlowClass
import KAM.III.RationalCandidate
import KAM.III.LedgerRationalNear

noncomputable section
namespace KAM.III
open Finset

def rationalLagExp (P : ℝ) (ν : ℕ) : ℝ := Real.log ν/Real.log P

theorem rationalLagExp_eq {P : ℝ} {ν : ℕ} (hP : 1 < P) (hν : 0 < ν) :
    (ν:ℝ)=P^(rationalLagExp P ν) := by
  have hlog : 0 < Real.log P := Real.log_pos hP
  rw [rationalLagExp,Real.rpow_def_of_pos (zero_lt_one.trans hP)]
  rw [show Real.log P*(Real.log (ν:ℝ)/Real.log P)=Real.log (ν:ℝ) by field_simp [hlog.ne']]
  exact (Real.exp_log (Nat.cast_pos.mpr hν)).symm

theorem slowLag_bounds {P ell : ℝ} (hP : 1 ≤ P) (i : Fin 8)
    (he : max 0 (alpha-ell) ≤ 0.00958) :
    let d := (paperClassBounds i).2.2+max 0 (alpha-ell)
    0 < slowLag P ell i ∧ (slowLag P ell i:ℝ) ≤ P^d ∧ P^d/2 ≤ (slowLag P ell i:ℝ) ∧
      0.016 ≤ d ∧ d ≤ 0.156 := by
  dsimp only
  let d := (paperClassBounds i).2.2+max 0 (alpha-ell)
  have h₀ := le_max_left (0:ℝ) (alpha-ell)
  have hd : 0.016 ≤ d ∧ d ≤ 0.156 := by
    fin_cases i <;> norm_num [d,paperClassBounds] <;> first | linarith | constructor <;> linarith
  have h₁ : 1 ≤ P^d := Real.one_le_rpow hP (by linarith only [hd.1])
  have hD : 0 < slowLag P ell i := Nat.floor_pos.mpr h₁
  have hD₁ : 1 ≤ (slowLag P ell i:ℝ) := Nat.one_le_cast.mpr hD
  refine ⟨hD,Nat.floor_le (by positivity),?_,hd⟩
  have H : P^d < (slowLag P ell i:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

theorem rationalLagExp_in_slowLag {P ell : ℝ} (hP : 1 < P) (i : Fin 8)
    (he : max 0 (alpha-ell) ≤ 0.00958) {ν : ℕ} (hν : ν ∈ Ico 1 (slowLag P ell i)) :
    0 ≤ rationalLagExp P ν ∧ rationalLagExp P ν ≤ 0.156 := by
  have hn := mem_Ico.mp hν
  have hn₁ : 1 ≤ (ν:ℝ) := Nat.one_le_cast.mpr hn.1
  have H := slowLag_bounds hP.le i he
  have hμ : rationalLagExp P ν ≤ (paperClassBounds i).2.2+max 0 (alpha-ell) := by
    apply (Real.rpow_le_rpow_left_iff hP).mp
    rw [← rationalLagExp_eq hP hn.1]
    exact (Nat.cast_le.mpr hn.2.le).trans H.2.1
  exact ⟨div_nonneg (Real.log_nonneg hn₁) (Real.log_pos hP).le,hμ.trans H.2.2.2.2⟩

theorem rational_layout_near {P U ν : ℕ} {C μ w : ℝ}
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < (U:ℝ))
    (hUlo : (P:ℝ)^(0.5:ℝ) ≤ 2*U) (hUhi : (U:ℝ) ≤ (P:ℝ)^(0.5:ℝ))
    (hν₀ : 0 < ν) (hν : (ν:ℝ)=(P:ℝ)^μ) (hμ : 0 ≤ μ)
    (hC : 0 ≤ C) (hw : w ≤ 0.00958) :
    ((Cells.nearby P U ν C w).card:ℝ) ≤
      (6*C+1)*(P:ℝ)^(rationalA+0.0484+μ-w) ∧
    ∀ j ∈ Cells.nearby P U ν C w, (U:ℝ)*|Cells.shift P U ν j| ≤
      2*C*(P:ℝ)^(-0.437+μ-w) := by
  have hP₀ : 0 < (P:ℝ) := zero_lt_one.trans_le hP
  let S := Cells.nearby P U ν C w
  have hS (j : ℤ) (hj : j ∈ S) :
      |Cells.shift P U ν j| ≤ C/P+C*((ν:ℝ)/U)*(P:ℝ)^(0.0484:ℝ)/(P:ℝ)^(0.5-rationalA+w) := by
    unfold S Cells.nearby at hj
    rw [if_neg hν₀.ne'] at hj
    simpa only [Cells.closeRadius,Cells.node_eq,Int.cast_natCast] using (mem_filter.mp hj).2
  have hJ (j : ℤ) (_hj : j ∈ S) :
      (j:ℝ)=(P:ℝ)*(Cells.shift P U ν j+(ν:ℝ)/U) := by
    rw [Cells.shift,Cells.node_eq,Cells.node_eq,Int.cast_natCast]
    field_simp [hP₀.ne',hU.ne']
    ring
  refine ⟨rational_near_count hP hU hUlo hC hν rfl rfl rationalA_range.1 hμ hw hJ hS,?_⟩
  intro j hj
  exact rational_near_scaled hP hU hUhi hC hν rfl rfl rationalA_range.2 hμ hw (hS j hj)

end KAM.III
