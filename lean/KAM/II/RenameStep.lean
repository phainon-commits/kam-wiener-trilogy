import KAM.II.RenameNewton

noncomputable section
namespace KAM.II
open I I.Strip I.Newton

/-- Paper II's normalized inverse correction on the actual strip lift.
The quadratic defect and all additional prefix costs concern the same
correction as its convergent Lagrange series. -/
theorem newton_correction {ω τ γ : ℝ} (hω : Irrational ω) (hτ : 0 ≤ τ) (hγ : 0 < γ)
    (hd : dioph ω τ γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {a σ e : ℝ} {F u : Strip.Seq}, 0 < σ → σ<a → a≤1 →
      Force F → Approx ω a e F u → 11200*B*e*σ^(-(2*τ+1))≤1 →
      ∃ U, LagrangeStep ω (a-σ) (σ/7) F u U ∧ U 0=0 ∧ Mem (a-σ) U ∧ Mem (a-σ) (D U) ∧
        size (a-σ) (U-u)+σ*size (a-σ) (D U-D u) ≤ 960*B*e*σ^(-(2*τ)) ∧
        (∀ z ∈ tube (a-σ), ‖Flux.defect (ω:ℂ) (eval F) (Newton.lift U) z‖ ≤
          112280*B*e^2*σ^(-(2*τ+1))) ∧
        (∀ {L M b c : ℝ}, 1≤L → 0<M → 0≤b → 0<c → PrefixMajorant ω L M b →
          ∀ j : ℕ, σ/7=c*(1/2:ℝ)^j/L →
          size (a-σ) (U-u)+σ*size (a-σ) (D U-D u) ≤
            960*(prefixSingleFactor b c)^2*e*M^2*((2:ℝ)^b)^j) ∧
        (RealSeq F → RealSeq u → RealSeq U) := by
  obtain ⟨C,hC,hStd⟩ := standard_bounds hτ
  let B := (base τ (C/γ))^2
  have hB : 0 < B := by unfold B base; positivity
  refine ⟨B,hB,?_⟩
  intro a σ e F u hσ hσa ha hF h hsmall
  let r := a-σ
  let s := σ/7
  let J := scale τ (C/γ) s
  have hr : 0 ≤ r := (sub_pos.mpr hσa).le
  have hs : 0 < s := by dsimp [s]; positivity
  have hin : inputWidth r s = a := by rw [inputWidth_eq]; dsimp [r,s]; ring
  have h2in : 2*s < inputWidth r s := by rw [inputWidth_eq]; linarith
  have hJ0 : 0 < J := scale_pos (div_pos hC hγ) hs
  have hJ : Costs ω (inputWidth r s) s J := costs_of_single hs h2in (hin.trans_le ha) hJ0.le
    (hStd hγ hd s hs)
  have hStep : Approx ω (inputWidth r s) e F u := by rwa [hin]
  have hscale : s⁻¹*J^2=7*B*σ^(-(2*τ+1)) := total_slope τ (C/γ) hσ
  have hbig : 1600*J^2*e≤s := by
    have h₁ : s⁻¹*(1600*J^2*e)≤1 := by
      calc
        _ = 1600*e*(s⁻¹*J^2) := by ring
        _ = 11200*B*e*σ^(-(2*τ+1)) := by rw [hscale]; ring
        _ ≤ 1 := hsmall
    rwa [inv_mul_eq_div,div_le_iff₀ hs,one_mul] at h₁
  have hE : 0 ≤ e := (norm_nonneg _).trans (h.error 0 (by simpa using hσ.trans hσa))
  have hJE : 0 ≤ J^2*e := mul_nonneg (sq_nonneg _) hE
  have hss : 40*J^2*e≤s := by linarith
  obtain ⟨U,htrace,hU0,hU,hDU,hCst,hdef⟩ := step hr hs hτ hγ hd hF hStep hJ hss
  have hLag := trace_lagrange_step hr hs hτ hγ hd hF hStep hJ hbig htrace
  refine ⟨U,hLag,hU0,hU,hDU,?_,?_,?_,htrace.real hr hs hF hStep.mem hStep.deriv⟩
  · obtain ⟨hsize,hsizeD⟩ := hCst J hJ
    refine (add_le_add hsize (mul_le_mul_of_nonneg_left hsizeD hσ.le)).trans_eq ?_
    have he : J^2=B*σ^(-(2*τ)) := total_scale τ (C/γ) hσ
    have hs' : σ*s⁻¹=7 := by dsimp [s]; field_simp
    calc
      _ = 120*J^2*e+(σ*s⁻¹)*(120*J^2*e) := by ring
      _ = _ := by rw [he,hs']; ring
  · intro z hz
    exact (hdef z hz).trans_eq (by rw [show 16040*s⁻¹*J^2 = 16040*(s⁻¹*J^2) by ring,hscale]; ring)
  · intro L M b c hL hM hb hc hm j hσj
    have h' := prefix_step_costs hm hω hL hM hb hc j
      (by rw [← hσj]; exact h2in) (hin.trans_le ha)
    rw [← hσj] at h'
    let V := (prefixSingleFactor b c*M)*((2:ℝ)^(b/2))^j
    obtain ⟨hsize,hsizeD⟩ := hCst V h'
    refine (add_le_add hsize (mul_le_mul_of_nonneg_left hsizeD hσ.le)).trans_eq ?_
    have hs' : σ*s⁻¹=7 := by dsimp [s]; field_simp
    calc
      _ = 120*V^2*e+(σ*s⁻¹)*(120*V^2*e) := by ring
      _ = _ := by
        rw [hs']
        dsimp only [V]
        have hpow : ((((2:ℝ)^(b/2))^j))^2 = ((2:ℝ)^b)^j := by
          rw [← pow_mul,mul_comm j 2,pow_mul _ 2 j,rpow_half_sq (by norm_num)]
        rw [mul_pow,mul_pow,hpow]
        ring

end KAM.II
