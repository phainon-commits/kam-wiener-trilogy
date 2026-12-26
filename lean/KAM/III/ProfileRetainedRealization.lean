import KAM.III.ProfileTestPrefix
import KAM.III.ProfileClusterLabels
import KAM.III.ProfileWeights
import KAM.II.ColumnWeighted
import KAM.III.ProfileMultipleTest

/-! Lower bound from the retained positive rows of a real cosine column. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Finset
open Wiener (X proj)

theorem label_inverse_lower {ω : ℝ} (hw : Irrational ω) (u : CF.Pair ω)
    {i j : ℤ} (hi : i=(u.Q:ℤ)+j*(u.q:ℤ)) (hi₀ : i ≠ 0) :
    (u.Q:ℝ)^2*w j*(1-8*(|clusterTheta u-golden|/(1-golden))) ≤
      4*Real.pi^2*((chord ω i)⁻¹)^2 := by
  let θ := clusterTheta u
  let δ := |θ-golden|
  let d := 1-golden
  let D := |(j:ℝ)-golden|
  let x := 1+δ/d
  have hd : 0 < d := by unfold d; linarith [golden_bounds.2]
  have hD : d ≤ D := by
    obtain ⟨hl,hr⟩ := golden_tight
    rcases (show j ≤ 0 ∨ 1 ≤ j by omega) with h|h
    · have hj : (j:ℝ) ≤ 0 := by exact_mod_cast h
      unfold D d
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hj : (1:ℝ) ≤ j := by exact_mod_cast h
      unfold D d
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hD₀ := hd.trans_le hD
  have hδ : 0 ≤ δ := abs_nonneg _
  have hx : 1 ≤ x := le_add_of_nonneg_right (div_nonneg hδ hd.le)
  have hx₀ := zero_lt_one.trans_le hx
  have hdist : |(j:ℝ)-θ| ≤ D*x := by
    have H := abs_add_le ((j:ℝ)-golden) (golden-θ)
    rw [show (j:ℝ)-golden+(golden-θ)=(j:ℝ)-θ by ring,abs_sub_comm golden θ] at H
    change |(j:ℝ)-θ| ≤ D+δ at H
    refine H.trans ?_
    unfold x
    have HH := mul_le_mul_of_nonneg_right hD (div_nonneg hδ hd.le)
    rw [mul_comm d,div_mul_cancel₀ _ hd.ne'] at HH
    rw [mul_add,mul_one]
    exact add_le_add_right HH _
  have hErr : err ω i ≤ u.x*|(j:ℝ)-θ| := by
    have hi' : i=(1:ℤ)*(u.Q:ℤ)+j*(u.q:ℤ) := by simpa only [one_mul] using hi
    have H := congrArg abs (cluster_signed_error u hi'
      (rfl : 1*u.P+j*u.p=1*u.P+j*u.p))
    rw [abs_mul,abs_mul,u.esign,one_mul,abs_of_pos u.xp] at H
    exact (round_le ((i:ℝ)*ω) (1*u.P+j*u.p)).trans_eq
      (by simpa only [Int.cast_one,one_mul,θ] using H)
  have hu : u.x ≤ 1/(u.Q:ℝ) := (le_div_iff₀ u.Qpos).mpr
    (by rw [mul_comm]; exact u.x_upper.le)
  have hC : chord ω i ≤ (2*Real.pi)*D*x/(u.Q:ℝ) := by
    have hh := mul_le_mul hu hdist (abs_nonneg ((j:ℝ)-θ)) (by positivity : 0 ≤ 1/(u.Q:ℝ))
    exact ((chord_upper ω i).trans (mul_le_mul_of_nonneg_left (hErr.trans hh) (by positivity))).trans_eq
      (by ring)
  have hC₀ := chord_pos hw hi₀
  have hInv := inv_anti₀ (sq_pos_of_pos hC₀) (pow_le_pow_left₀ hC₀.le hC 2)
  have hpow : x^(-r-2) ≤ ((x:ℝ)^2)⁻¹ := by
    rw [← Real.rpow_two x,← Real.rpow_neg hx₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [r])
  have hLower : 1-8*(δ/d) ≤ ((x:ℝ)^2)⁻¹ := (inverse_power_rounding hx le_rfl).trans hpow
  calc
    _ ≤ (u.Q:ℝ)^2*w j*((x:ℝ)^2)⁻¹ := mul_le_mul_of_nonneg_left hLower (by unfold w; positivity)
    _ = 4*Real.pi^2*(((2*Real.pi)*D*x/(u.Q:ℝ))^2)⁻¹ := by
      have hW : w j=(D^2)⁻¹ := by unfold w D; rw [sq_abs]
      rw [hW]
      field_simp [u.Qpos.ne',Real.pi_ne_zero,hD₀.ne',hx₀.ne']
      ring
    _ ≤ _ := by rw [inv_pow]; exact mul_le_mul_of_nonneg_left hInv (by positivity)

theorem retained_real_column_lower {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (j : ℕ) {N : ℕ} (reg : Shell.Regime ω 2 1 C r) (i : Hidden N)
    (hLQ : (i.L:ℝ) ≤ 2*(h.Q j:ℝ)) (G : X) (hg : ‖G‖ ≤ Shell.small 2 C r)
    (hGp : proj i.L G=G) (S : Finset ℤ) {error : ℝ}
    (he : 0 ≤ error) (witness : ℤ → ℂ)
    (hband : ∀ n ∈ S, (h.Q j:ℤ)+n*(h.P j:ℤ) ∈ centralRows i.L)
    (hcoeff : ∀ n ∈ S, ‖witness n‖-error ≤
      ‖carrier (i.L:ℤ) (axis ω r 0 G) ((h.Q j:ℤ)+n*(h.P j:ℤ))‖)
    (hθ : 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden)) ≤ 1) :
    let u := CF.pair hw (h.index j+1)
    let Q := (h.Q j:ℝ)
    let δ := 8*(|clusterTheta u-golden|/(1-golden))
    let J := testInverseConstant*Q
    Q^2*(i.L:ℝ)^(-r)*(1-δ)*
      ((∑ n ∈ S, w n*‖witness n‖)-mass*error) ≤
        4*Real.pi^2*(‖Hidden.v ω r 0 G i‖+
          1962*Shell.conversion 0*J^2*Real.exp (4*Real.pi)*(i.L:ℝ)^(-r)*
            size ((1/32:ℝ)/i.L) (D (axis ω r 0 G))) := by
  let u := CF.pair hw (h.index j+1)
  let Q := (h.Q j:ℝ)
  let δ := 8*(|clusterTheta u-golden|/(1-golden))
  let k (n : ℤ) := (h.Q j:ℤ)+n*(h.P j:ℤ)
  let F := carrier (i.L:ℤ) (axis ω r 0 G)
  let J := testInverseConstant*Q
  let A := 4*Real.pi^2
  have hQ := u.Qpos
  have hP := u.qpos
  have hA : 0 < A := by unfold A; positivity
  have hδ : 0 ≤ 1-δ := sub_nonneg.mpr hθ
  have hk₀ (n) (hn : n ∈ S) : k n ≠ 0 := by
    have H := hband n hn
    change k n ∈ centralRows i.L at H
    intro hzero
    rw [KAM.II.central_mem i.pos,hzero,Int.cast_zero,zero_sub,abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)] at H
    linarith [(show 0 < (i.L:ℝ) from Nat.cast_pos.mpr i.pos)]
  have hInj : Set.InjOn k (↑S : Set ℤ) := by
    intro v hv w hw he
    unfold k at he
    have H := add_left_cancel he
    exact (mul_left_inj' (show (h.P j:ℤ) ≠ 0 by exact_mod_cast hP.ne')).mp H
  have hrow (n) (hn : n ∈ S) :
      Q^2*(1-δ)*(w n*‖F (k n)‖) ≤ A*portion ω 0 i.L F (k n) := by
    have hL := label_inverse_lower hw u (i:=k n) (by unfold k; rfl) (hk₀ n hn)
    change Q^2*w n*(1-δ) ≤ A*((chord ω (k n))⁻¹)^2 at hL
    have hp := mul_le_mul_of_nonneg_right hL (norm_nonneg (F (k n)))
    rw [portion,if_pos (hband n hn),Wiener.weight,Real.rpow_zero,one_mul,flat_norm]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hp
  have hs : (∑ n ∈ S, portion ω 0 i.L F (k n)) ≤ ∑' n, portion ω 0 i.L F n := by
    rw [← Finset.sum_image hInj]
    exact (summable_portion ω 0 i.L F).sum_le_tsum _ (fun n _ => by
      unfold portion; split <;> positivity [Wiener.weight_pos 0 n])
  have hf : (∑ n ∈ S, w n*‖F (k n)‖) ≥ (∑ n ∈ S, w n*‖witness n‖)-mass*error := by
    have HH := Finset.sum_le_sum (s:=S) (fun n hn =>
      mul_le_mul_of_nonneg_left (hcoeff n hn) (weight_nonneg n))
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at HH
    have hm := mul_le_mul_of_nonneg_right (weight_summable.sum_le_tsum S
      (fun n _ => weight_nonneg n)) he
    change (∑ n ∈ S,w n*‖witness n‖)-(∑ n ∈ S,w n)*error ≤ ∑ n ∈ S,w n*‖F (k n)‖ at HH
    change (∑ n ∈ S,w n)*error ≤ mass*error at hm
    linarith only [HH,hm]
  have hS := Finset.sum_le_sum (s:=S) hrow
  simp only [← Finset.mul_sum] at hS
  have hlarge := (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ Q^2*(1-δ))).trans
    (hS.trans (mul_le_mul_of_nonneg_left hs hA.le))
  have hlarge' := mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg
    (Nat.cast_nonneg (α:=ℝ) i.L) (-r))
  obtain ⟨hc,_⟩ := test_prefix_cost h j i.L i.pos hLQ
  have hdiag := column_diagonal (N:=N) h.data reg i.pos hg hGp hc i.unit
  have hportion := sum_portion (N:=N) h.data i.pos F
  rw [sub_zero] at hportion
  have hD := (abs_le.mp hdiag).1
  have hMain : (i.L:ℝ)^(-r)*(∑' n, portion ω 0 i.L F n) ≤
      ‖Hidden.v ω r 0 G i‖+
      1962*Shell.conversion 0*J^2*Real.exp (4*Real.pi)*(i.L:ℝ)^(-r)*
            size ((1/32:ℝ)/i.L) (D (axis ω r 0 G)) := by
    rw [hportion]
    simp only [Real.rpow_zero,mul_one,sub_zero] at hD
    change -_ ≤ ‖Hidden.v ω r 0 G i‖-rho ω r N*centralValue ω r 0 N i.L F at hD
    linarith only [hD]
  have hB := mul_le_mul_of_nonneg_left hMain hA.le
  change Q^2*(i.L:ℝ)^(-r)*(1-δ)*_ ≤ A*_
  nlinarith only [hlarge',hB]

end KAM.III.Profile
