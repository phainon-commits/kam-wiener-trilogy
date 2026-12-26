import KAM.III.RotationBound

/-! Uniform derivative bounds on the actual Jacobi column and its
one-inverse edge during a finite-prefix increment. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)

def rotationEdgeConstant : ℝ := 320^4*20*Real.exp (4*Real.pi)
def rotationVelocityConstant : ℝ := 320^4*60*Real.exp (4*Real.pi)
def rotationCurvatureConstant : ℝ := scaledCurvatureBound (2*160^4)

def globalInverseConstant (C : ℝ) : ℝ := 128^2*C

theorem globalInverse {ω C : ℝ} (h : Shell.Regime ω 2 1 C r) {L : ℕ} (hL : 0 < L) :
    SingleCost ω ((1/128:ℝ)/L) (globalInverseConstant C*(L:ℝ)^2) := by
  have ht : SingleCost ω ((1/128:ℝ)/L) (scale 2 C ((1/128:ℝ)/L)) := h.bounds _ (by positivity)
  have he : scale 2 C ((1/128:ℝ)/L) = globalInverseConstant C*(L:ℝ)^2 := by
    unfold scale globalInverseConstant
    rw [Real.rpow_neg (by positivity),Real.rpow_two,← inv_pow,inv_div]
    ring
  rw [he] at ht
  exact @ht

theorem physical_curvature_jet_bound {ω C : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 1 C r) {L : ℕ} (hL : 0 < L) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hp : proj L f = f)
    (x : ℝ) {n : ℕ} (hn : n ≤ 3) :
    |scaledCurvatureJet (L:ℝ) (fun k => evalJet (slope (axis ω r 0 f)) k x) n| ≤
      rotationCurvatureConstant := by
  have hu := (finite_prefix h hw le_rfl hL hf hp).1
  have hs : 0 < (1/32:ℝ)/L := by positivity
  have ha := mem_slope hu.deriv
  have ha' := slope_size hu.deriv hu.small
  have hA : 1/2 ≤ evalJet (slope (axis ω r 0 f)) 0 x := by
    rw [evalJet,fourierJet_zero,eval_slope hu.deriv (by simpa using hs.le),Complex.add_re,
      Complex.one_re]
    exact physicalSlope_ge hu hs.le x
  refine scaledCurvatureJet_bound (by positivity) (by positivity) hA (fun k hk => ?_) hn
  have hk' : k ≤ 4 := (Finset.mem_Icc.mp hk).2
  have ht := evalJet_scaled_bound hL (by norm_num : (0:ℝ) < 1/32) (by norm_num)
    ha ha' hk' x
  norm_num [rotationScaledJet] at ht ⊢
  exact ht

theorem physical_velocity_data {ω C J m : ℝ} (hw : Irrational ω)
    (h : Shell.Regime ω 2 1 C r) {L : ℕ} (hL : 0 < L) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hp : proj L f = f) {z : ℂ}
    (hz : ‖z‖ = 1) (hm : 0 ≤ m) (_hJ : 0 ≤ J)
    (hCost : SingleCost ω ((1/128:ℝ)/L) J) :
    ∃ w : Strip.Seq, Mem ((1/64:ℝ)/L) w ∧
      Jet.unpack 0 (column ω r 0 f (m • cosine L z hz)) =
        conv (slope (axis ω r 0 f)) w ∧
      (∀ x : ℝ, ∀ k ≤ 4, |rotationScaledJet (L:ℝ) (fun j => evalJet w j x) k| ≤
        rotationVelocityConstant * m * (L:ℝ)^(-r) * J^2) ∧
      ∀ x : ℝ, ∀ k ≤ 4, |rotationScaledJet (L:ℝ)
        (fun j => evalJet w j (x+ω)-evalJet w j x) k| ≤
        rotationEdgeConstant * m * (L:ℝ)^(-r) * J := by
  let u := axis ω r 0 f
  let H := m • cosine L z hz
  let ρ := (1/32:ℝ)/L
  let σ := (1/128:ℝ)/L
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hρ' : ρ ≤ 1 := by
    dsimp [ρ]
    rw [div_le_iff₀ (by positivity)]
    linarith [show (1:ℝ) ≤ L from Nat.one_le_cast.mpr hL]
  have hrel : ρ-σ-σ = (1/64:ℝ)/L := by dsimp [ρ,σ]; ring
  have hsig : 2*σ < ρ := by linarith [show 0 < (1/64:ℝ)/L by positivity]
  have hfU := (finite_prefix h hw le_rfl hL hf hp).1
  have hH : proj L H = H := by rw [show H=m • cosine L z hz from rfl,map_smul,cosine_proj hL z hz]
  obtain ⟨b,hb,hb',hi,hb₀,_⟩ := slope_reciprocal_small ω hρ.le hfU.deriv hfU.small
  have ha := mem_slope hfU.deriv
  have ha' := slope_size hfU.deriv hfU.small
  have hJac : Mem ρ (jacobi ω u) := (ha.product (ha.translate_bound ω).1 hρ.le).1
  obtain ⟨hG,hG'⟩ := source_sup hfU (Jet.unpack_real _ _).2 hρ
    (by rw [← mul_div_assoc]; gcongr; norm_num) (by positivity : (0:ℝ) < L)
    (force_of_proj r hH)
  have hGsize : size (2/(L:ℝ)) (Jet.unpack r H) ≤ m*Real.exp (4*Real.pi)*(L:ℝ)^(-r) := by
    dsimp [H]
    rw [Shell.real_scalar, ((force_of_proj r (cosine_proj hL z hz)).1 (2/(L:ℝ))).scale m |>.2,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm]
    exact (mul_le_mul_of_nonneg_left (cosine_source r hL z hz) hm).trans_eq (by ring)
  have ht := tangentialVelocity_bounds h.dio h.tau h.gamma hσ hsig hρ'
    hCost ha ha' hb hb' hb₀ hi hJac hG hG'
  let w := tangentialVelocity ω u b (compose (Jet.unpack r H) u)
  have hmatch := column_jacobi h hw le_rfl hL hf hp hH
    (hb.restrict (by dsimp [ρ]; gcongr; norm_num)).1 hi hb₀
  have hwm : Mem ((1/64:ℝ)/L) w := hrel ▸ ht.1
  have hwb : size ((1/64:ℝ)/L) w ≤
      60*J^2*(m*Real.exp (4*Real.pi)*(L:ℝ)^(-r)) := by
    have hh := ht.2.1.trans (mul_le_mul_of_nonneg_left hGsize (by positivity))
    rwa [hrel] at hh
  have hEm := ht.2.2.1.restrict (show (1/64:ℝ)/L ≤ ρ-σ by linarith)
  have hEb := hEm.2.trans (ht.2.2.2.1.trans (mul_le_mul_of_nonneg_left hGsize (by positivity)))
  refine ⟨w,hwm,hmatch.trans ht.2.2.2.2,?_ ,?_⟩
  · intro x k hk
    have hh := evalJet_scaled_bound hL (by norm_num : (0:ℝ) < 1/64) (by norm_num) hwm hwb hk x
    refine hh.trans_eq ?_
    unfold rotationVelocityConstant
    norm_num [Nat.cast_ofNat]
    ring
  · intro x k hk
    have hh := evalJet_scaled_bound hL (by norm_num : (0:ℝ) < 1/64) (by norm_num) hEm.1 hEb hk x
    change |rotationScaledJet (L:ℝ) (fun j => evalJet (edgeDifference ω w) j x) k| ≤ _ at hh
    simp_rw [evalJet_edge hwm (by positivity : 0 < (1/64:ℝ)/L)] at hh
    refine hh.trans_eq ?_
    unfold rotationEdgeConstant
    norm_num [Nat.cast_ofNat]
    ring

end KAM.III




