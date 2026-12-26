import KAM.II.PureCurvature

noncomputable section
namespace KAM.II.Pure
open I I.Strip I.Newton

/-- Actual reverse-sideband data for the unshifted observed cosine.
The scale (m i W_q) appears both in the full Fourier mass and the derivative bound. -/
theorem reverse_mass_common {τ γ C r s : ℝ} (hτ : 0 ≤ τ) (hγ : 0 < γ) (hC : 0 < C)
    (hr : 2*τ+1 ≤ r) (hs : 0 ≤ s) :
    ∃ η c D₀ : ℝ, 0 < η ∧ 0 < c ∧ 0 < D₀ ∧
      ∀ {ω : ℝ}, Shell.Regime ω τ γ C r → Irrational ω →
      ∀ (q i : ℕ), 0 < q → 0 < i → ∀ m : ℝ, 0 < m → m ≤ η →
      ∃ ψ d : ℝ → ℝ,
        (∀ x, HasDerivAt ψ (d x) x) ∧ Continuous d ∧
        Function.Periodic (fun x => Packet.waveR (ψ x)) 1 ∧
        (∀ x, |d x| ≤ D₀*(m*(i:ℝ)*strength ω r q)) ∧
        Summable (fun j : ℤ => ‖Packet.packetFourier ψ j‖) ∧
        c*Real.sqrt (m*(i:ℝ)*strength ω r q) ≤ ∑' j : ℤ, ‖Packet.packetFourier ψ j‖ ∧
        (∀ L : ℕ, (L:ℂ) * (if (q:ℤ) ∣ (i:ℤ)-(L:ℤ) then Packet.packetFourier ψ
          (((i:ℤ)-(L:ℤ))/(q:ℤ)) else 0) =
          (i:ℂ) * carrier (L:ℤ) (axis ω r s (m • cosine q 1 (norm_one : ‖(1:ℂ)‖=1))) (i:ℤ)) := by
  obtain ⟨η₀,B,hη₀,hB,hR⟩ := uniform_restart hτ hγ hr
  let A := γ⁻¹^2
  let X := expBound+B*η₀
  let B' := B+4*X^2*A
  have hA : 0 < A := by unfold A; positivity
  have hX : 0 < X := by unfold X; have := expBound_pos; positivity
  have hB' : 0 < B' := by unfold B'; positivity
  let η := min η₀ (min (Shell.small τ C r) (min (1/(8*X*A)) (1/(256*B'))))
  have hη : 0 < η := by
    exact lt_min hη₀ (lt_min (Shell.small_pos τ hC r) (lt_min (by positivity) (by positivity)))
  let c := (1/6:ℝ)/oscillatoryConst
  let D₀ := 16*X
  refine ⟨η,c,D₀,hη,div_pos (by norm_num) oscillatoryConst_pos,by unfold D₀; positivity,?_⟩
  intro ω h hw q i hq hi m hm hmη
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hi' : (0:ℝ) < i := Nat.cast_pos.mpr hi
  have hηm : m ≤ η₀ := hmη.trans (min_le_left _ _)
  have hηs : m ≤ Shell.small τ C r := hmη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηn : m ≤ min (1/(8*X*A)) (1/(256*B')) :=
    hmη.trans ((min_le_right _ _).trans (min_le_right _ _))
  let ν := (i:ℝ)/q
  let a := m*(q:ℝ)*strength ω r q
  have hν : 0 < ν := div_pos hi' hq'
  have ha : 0 < a := by
    unfold a strength
    have hd := chord_pos hw (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0)
    positivity
  have haA : a ≤ A*m := by
    unfold a A
    rw [mul_assoc,mul_comm _ m]
    exact mul_le_mul_of_nonneg_left (strength_bound hγ h.dio hr hq) hm.le
  have hνa : ν*a = m*(i:ℝ)*strength ω r q := by
    unfold ν a
    field_simp [hq'.ne']
  have haS : X*a ≤ 1/8 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8*X*A)).1
      (hηn.trans (min_le_left _ _))
    have hxa := mul_le_mul_of_nonneg_left haA hX.le
    linarith
  have hBill : B'*m*a ≤ a/256 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 256*B')).1
      (hηn.trans (min_le_right _ _))
    have hx : B'*m ≤ 1/256 := by linarith
    exact (mul_le_mul_of_nonneg_right hx ha.le).trans_eq (by ring)
  have hz : ‖(1:ℂ)‖ = 1 := norm_one
  obtain ⟨u,hu,hur,hu'⟩ := hR hw h.dio q hq m hm.le hηm 1 hz
  have hux : size (1/2) u ≤ X*a := (relative_size u hu.mem a m B ha.le 1 hz hu').trans
    (by unfold X; gcongr)
  obtain ⟨v,hv,_,hvS,hvE,hInv⟩ := inverse_profile hu.mem hur a m A B X ha.le hX.le haA hux haS 1 hu'
  let ψ := displacementPhase v (-ν)
  let d := firstPhase v (-ν)
  let dd := secondPhase v (-ν)
  obtain ⟨hψ,hd,hc,hcc,hd₁,hdd⟩ := derivatives_at_axis hv (-ν)
  have hp : Function.Periodic (fun x => Packet.waveR (ψ x)) 1 :=
    fun x => congrArg Packet.waveR (displacement_periodic v (-ν) x)
  let K := 256*ν*(X*a)
  have hK : 0 ≤ K := by unfold K; positivity
  have hK' (x : ℝ) : |dd x| ≤ K := by
    have hh := hdd x
    rw [abs_neg,abs_of_pos hν] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hvS (by positivity))
  let μ := Real.sqrt (ν*a)
  have hμ : 0 < μ := Real.sqrt_pos.2 (mul_pos hν ha)
  have hμsq : μ^2 = ν*a := Real.sq_sqrt (mul_nonneg hν.le ha.le)
  obtain ⟨haSum, haLower⟩ := arc_mass 0 (1/6) μ K (by norm_num) hμ hK ψ d dd hψ hd hcc hK'
    (fun x hx => hμsq ▸ inverse_arc hv a ν ha.le hν.le (hvE.trans hBill) x hx) hp
  refine ⟨ψ,d,hψ,hc,hp,?_,haSum,?_,?_⟩
  · intro x
    have hh := hd₁ x
    rw [abs_neg,abs_of_pos hν] at hh
    change |firstPhase v (-ν) x| ≤ D₀*_
    apply hh.trans ((mul_le_mul_of_nonneg_left hvS (by positivity)).trans_eq ?_)
    rw [← hνa]
    unfold D₀
    ring
  · apply le_trans (le_of_eq _) haLower
    unfold c μ
    rw [hνa]
    ring
  · intro L
    let u0 := axis ω r s (m • cosine q 1 hz)
    have hpj : Wiener.proj q (m • cosine q 1 hz) = m • cosine q 1 hz := by rw [map_smul,cosine_proj hq]
    have hnm : ‖m • cosine q 1 hz‖ ≤ Shell.small τ C r := by
      simpa [norm_smul,cosine_norm hq,Real.norm_of_nonneg hm.le] using hηs
    have hU := (finite_prefix h hw hs hq hnm hpj).1
    have hUR : RealSeq u0 := (Jet.unpack_real _ _).2
    have hLift := actual_pure_lift h hw hs hq hm.le hηs 1 hz (by norm_num) hu hur
    have hh := reverse_row hq (by positivity) hU hUR hLift hv hInv (L:ℤ) (i:ℤ)
    simpa only [Int.cast_natCast, ψ, ν, neg_div] using hh

theorem reverse_mass_uniform {τ γ r s : ℝ} (hτ : 1 ≤ τ) (hγ : 0 < γ)
    (hr : 2*τ+1 ≤ r) (hs : 0 ≤ s) :
    ∃ η c D₀ : ℝ, 0 < η ∧ 0 < c ∧ 0 < D₀ ∧
      ∀ {ω : ℝ}, Assumptions ω τ γ r s →
      ∀ (q i : ℕ), 0 < q → 0 < i → ∀ m : ℝ, 0 < m → m ≤ η →
      ∃ ψ d : ℝ → ℝ,
        (∀ x, HasDerivAt ψ (d x) x) ∧ Continuous d ∧
        Function.Periodic (fun x => Packet.waveR (ψ x)) 1 ∧
        (∀ x, |d x| ≤ D₀*(m*(i:ℝ)*strength ω r q)) ∧
        Summable (fun j : ℤ => ‖Packet.packetFourier ψ j‖) ∧
        c*Real.sqrt (m*(i:ℝ)*strength ω r q) ≤ ∑' j : ℤ, ‖Packet.packetFourier ψ j‖ ∧
        (∀ L : ℕ, (L:ℂ) * (if (q:ℤ) ∣ (i:ℤ)-(L:ℤ) then Packet.packetFourier ψ
          (((i:ℤ)-(L:ℤ))/(q:ℤ)) else 0) =
          (i:ℂ) * carrier (L:ℤ) (axis ω r s (m • cosine q 1 (norm_one : ‖(1:ℂ)‖=1))) (i:ℤ)) := by
  obtain ⟨C,hC,_,hReg⟩ := common_regime hτ hγ r
  obtain ⟨η,c,D₀,hη,hc,hD₀,hMass⟩ := reverse_mass_common (zero_le_one.trans hτ) hγ hC hr hs
  exact ⟨η,c,D₀,hη,hc,hD₀,fun a => hMass (hReg a) a.irr⟩

end KAM.II.Pure


