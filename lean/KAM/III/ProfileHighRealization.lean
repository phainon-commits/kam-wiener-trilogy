import KAM.III.ProfileRetainedRealization
import KAM.III.ProfileBudget

/-! The exact observation price in a high-cluster realization test. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.II
open Wiener (X proj)

theorem price_realization_score {x p value ε E S : ℝ}
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hxP : x ≤ p+ε)
    (hval : 0 ≤ value) (hval₁ : value ≤ 12) (hε : 0 ≤ ε) (hE : 0 ≤ E)
    (hS : value-E ≤ S) :
    (1-p)*value-(12*ε+E) ≤ (1-x)*S := by
  have H₁ := mul_le_mul_of_nonneg_right (show 1-p-ε ≤ 1-x by linarith) hval
  have H₂ := mul_le_mul_of_nonneg_left hval₁ hε
  have H₃ := mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hx₁)
  have H₄ := mul_le_mul_of_nonneg_right (sub_le_self (1:ℝ) hx) hE
  nlinarith only [H₁,H₂,H₃,H₄]

theorem high_realization_gap {ω Creg t ε eCol eProfile : ℝ} {hw : Irrational ω}
    (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 Creg r) (j N : ℕ)
    (ht : 0 < t) (hS : t ≤ Shell.small 2 Creg r)
    (i : Hidden N) (hL : (h.Q j:ℝ) ≤ i.L) (hLQ : (i.L:ℝ) ≤ 2*(h.Q j:ℝ))
    (G : X) (hG : ‖G‖ ≤ t) (hGproj : proj N G=G)
    (p : Phase) (b : ℤ)
    (hε : 0 ≤ ε) (heCol : 0 ≤ eCol) (_heProfile : 0 ≤ eProfile)
    (hPaid : ‖G‖/t ≤ 2*Real.pi*p.cost/clusterBudget (h.P j) (h.Q j) t+ε)
    (hBudget : C (clusterBudget (h.P j) (h.Q j) t)-eProfile ≤
      (1-2*Real.pi*p.cost/clusterBudget (h.P j) (h.Q j) t)*B b p)
    (hNorm : (h.Q j:ℝ)^(2-r)*(B b p-eCol) ≤ 4*Real.pi^2*‖Hidden.v ω r 0 G i‖) :
    ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f = proj N g ∧
      2*t*(h.Q j:ℝ)^(2-r)*
        (C (clusterBudget (h.P j) (h.Q j) t)-
          (eProfile+12*ε+eCol+4*Real.pi^2*realizationConstant*t*(h.Q j:ℝ)^(3-r))) ≤
      4*Real.pi^2*‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  let Q : ℝ := h.Q j
  let L : ℝ := i.L
  let U := realizationConstant*Q^4*L^(1-2*r)*(t-‖G‖)
  let R := Q^(2-r)
  let eTest := 4*Real.pi^2*realizationConstant*t*Q^(3-r)
  let T := clusterBudget (h.P j) (h.Q j) t
  have hQ : 0 < Q := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hR : 0 < R := Real.rpow_pos_of_pos hQ _
  have hb : 0 ≤ t-‖G‖ := sub_nonneg.mpr hG
  have hPos : 0 ≤ realizationConstant := realizationConstant_nonneg
  have hCt : 0 ≤ eTest := by unfold eTest; positivity
  have hTest : 4*Real.pi^2*U ≤ R*eTest := by
    have hp := Real.rpow_le_rpow_of_nonpos hQ hL (by norm_num [r] : 1-2*r≤0)
    have hP := mul_le_mul hp (sub_le_self t (norm_nonneg G)) hb (by positivity : 0 ≤ Q^(1-2*r))
    have H := mul_le_mul_of_nonneg_left hP (show 0 ≤ 4*Real.pi^2*realizationConstant*Q^4 by positivity)
    unfold U R eTest
    rw [show 4*Real.pi^2*(realizationConstant*Q^4*L^(1-2*r)*(t-‖G‖)) =
        (4*Real.pi^2*realizationConstant*Q^4)*(L^(1-2*r)*(t-‖G‖)) by ring]
    refine H.trans_eq ?_
    have hQp : Q^4*Q^(1-2*r)=Q^(2-r)*Q^(3-r) := by
      rw [← Real.rpow_natCast Q 4,← Real.rpow_add hQ,← Real.rpow_add hQ]
      congr 1
      push_cast
      ring
    rw [show 4*Real.pi^2*realizationConstant*Q^4*(Q^(1-2*r)*t)=
      (4*Real.pi^2*realizationConstant*t)*(Q^4*Q^(1-2*r)) by ring,hQp]
    ring
  have hColumn : B b p-(eCol+eTest) ≤ (4*Real.pi^2*(‖Hidden.v ω r 0 G i‖-U))/R := by
    apply (le_div_iff₀ hR).mpr
    have H := sub_le_sub (show R*(B b p-eCol) ≤ 4*Real.pi^2*‖Hidden.v ω r 0 G i‖ from hNorm) hTest
    nlinarith only [H]
  have hDim := price_realization_score (show 0 ≤ ‖G‖/t by positivity) ((div_le_one₀ ht).mpr hG)
    hPaid (B_nonneg b p) ((B_le_mass b p).trans mass_lt.le) hε (add_nonneg heCol hCt) hColumn
  have hTarget : C T-(eProfile+12*ε+eCol+eTest) ≤
      (1-‖G‖/t)*(4*Real.pi^2*(‖Hidden.v ω r 0 G i‖-U)/R) := by
    change C T-eProfile ≤ (1-2*Real.pi*p.cost/T)*B b p at hBudget
    linarith only [hBudget,hDim]
  obtain ⟨f,g,hf,hg,hproj,hGap⟩ := physical_sparse_cosine_test h j reg hS i hLQ G hG hGproj
  refine ⟨f,g,hf,hg,hproj,?_⟩
  have hSc := mul_le_mul_of_nonneg_left hTarget (show 0 ≤ 2*t*R by positivity)
  have hScale : (2*t*R)*((1-‖G‖/t)*(4*Real.pi^2*(‖Hidden.v ω r 0 G i‖-U)/R)) =
      (4*Real.pi^2)*(2*((t-‖G‖)*(‖Hidden.v ω r 0 G i‖-U))) := by
    field_simp [ht.ne',hR.ne']
  rw [hScale] at hSc
  exact hSc.trans (mul_le_mul_of_nonneg_left hGap (by positivity))

end KAM.III.Profile
