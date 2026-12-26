import KAM.II.PureResidue
import KAM.II.PrefixTheorem

noncomputable section
namespace KAM.II.Pure
open I I.Strip I.Newton

theorem relative_size (u : Seq) (hu : Mem (1/2) u)
    (a m B : ℝ) (ha : 0 ≤ a) (z : ℂ) (hz : ‖z‖ = 1)
    (he : size (1/2) (u-unitWave (-a) z) ≤ B*m*a) :
    size (1/2) u ≤ (expBound+B*m)*a := by
  let v := unitWave (-a) z
  have hv := mem_unitWave (-a) z (1/2)
  have h₀ : size (1/2) v ≤ a*expBound :=
    ((mem_unitWave (-a) z 2).restrict (by norm_num : (1/2:ℝ) ≤ 2)).2.trans
      (by simpa [v,abs_of_nonneg ha] using norm_unitWave (-a) z hz)
  have hsum := (((hu.sub hv).1.add hv).2)
  rw [sub_add_cancel] at hsum
  exact (hsum.trans (add_le_add he h₀)).trans_eq (by ring)

/-- Upper residue mass for the genuine one-frequency background. -/
theorem qmass_common {τ γ C r s : ℝ} (hτ : 0 ≤ τ) (hγ : 0 < γ) (hC : 0 < C)
    (hs : 0 ≤ s) (hr : 2*τ+1 ≤ r) :
    ∃ η Cq : ℝ, 0 < η ∧ 0 < Cq ∧
      ∀ {ω : ℝ}, Shell.Regime ω τ γ C r → Irrational ω →
      ∀ (q P L : ℕ), 0 < q → 0 < P → ∀ (m t : ℝ),
        0 ≤ m → m ≤ t → t ≤ η → ∀ (z : ℂ) (hz : ‖z‖ = 1),
        ResidueBound P (carrier (L:ℤ) (axis ω r s (m • cosine q z hz)))
          (Cq*(1+((Nat.gcd q P:ℝ)/P)*Real.sqrt (t*(L:ℝ)*strength ω r q))) := by
  obtain ⟨η₀,B,hη₀,hB,hRestart⟩ := uniform_restart hτ hγ hr
  let η := min η₀ (Shell.small τ C r)
  have hη : 0 < η := lt_min hη₀ (Shell.small_pos τ hC r)
  let J := 16*(expBound+B*η₀)
  have hJ : 0 < J := by unfold J; have := expBound_pos; positivity
  let Cq := Packet.residueConst*(1+Real.sqrt J)
  have hCq : 0 < Cq := by
    unfold Cq
    have := Packet.residueConst_pos
    positivity
  refine ⟨η,Cq,hη,hCq,?_⟩
  intro ω h hw q P L hq hP m t hm hmt hηt z hz
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hm₀ : m ≤ η₀ := hmt.trans (hηt.trans (min_le_left _ _))
  have hmS : m ≤ Shell.small τ C r := hmt.trans (hηt.trans (min_le_right _ _))
  let a := m*(q:ℝ)*strength ω r q
  have hW := strength_nonneg ω r q
  have ha : 0 ≤ a := by unfold a; positivity
  obtain ⟨u,hu,hur,hu'⟩ := hRestart hw h.dio q hq m hm hm₀ z hz
  have hsize := relative_size u hu.mem a m B ha z hz hu'
  have hsize' : size (1/2) u ≤ (expBound+B*η₀)*a := hsize.trans (by gcongr)
  let U := axis ω r s (m • cosine q z hz)
  let r₀ := (1/32:ℝ)/(q:ℝ)
  have hr₀ : 0 ≤ r₀ := by unfold r₀; positivity
  have hpj : Wiener.proj q (m • cosine q z hz) = m • cosine q z hz := by rw [map_smul,cosine_proj hq]
  have hnm : ‖m • cosine q z hz‖ ≤ Shell.small τ C r := by
    simpa [norm_smul,cosine_norm hq,Real.norm_of_nonneg hm] using hmS
  have hU : Mem r₀ U := (finite_prefix h hw hs hq hnm hpj).1.mem
  have hUR : RealSeq U := (Jet.unpack_real _ _).2
  have hLift := actual_pure_lift h hw hs hq hm hmS z hz (by norm_num) hu hur
  let ψ := displacementPhase u ((L:ℝ)/q)
  have hrow := scaled_carrier_row hq hr₀ hU hUR hLift hu.mem L
  obtain ⟨d, dd, hp, hd, hc, hb⟩ := phase_data hu.mem ((L:ℝ)/q)
  have ht : 0 ≤ t := hm.trans hmt
  let K := J*(t*(L:ℝ)*strength ω r q)
  have hK : 0 ≤ K := by unfold K; positivity
  have hcurv (x : ℝ) : |dd x| ≤ K := by
    refine (hb x).trans ?_
    calc
      _ = 16*((L:ℝ)/q)*size (1/2) u := by rw [abs_of_nonneg (by positivity)]
      _ ≤ 16*((L:ℝ)/q)*((expBound+B*η₀)*a) := by gcongr
      _ = J*(m*(L:ℝ)*strength ω r q) := by unfold J a; field_simp [hq'.ne']
      _ ≤ _ := by unfold K; gcongr
  have hper : Function.Periodic (fun x => Packet.waveR (ψ x)) 1 :=
    fun x => congrArg Packet.waveR (displacement_periodic u ((L:ℝ)/q) x)
  apply carrier_residue q P hq hP L U ψ _ hrow
  intro b
  apply (progression_bound ψ d dd K hP hK hp hd hc hcurv hper (L:ℤ) b).trans
  rw [Nat.gcd_comm P q]
  unfold Cq K
  rw [Real.sqrt_mul hJ.le]
  have hR := Packet.residueConst_pos
  have hG : 0 ≤ (Nat.gcd q P:ℝ)/(P:ℝ) := by positivity
  have hF : 0 ≤ Real.sqrt (t*(L:ℝ)*strength ω r q) := Real.sqrt_nonneg _
  have ht₁ : 0 ≤ (Nat.gcd q P:ℝ)/(P:ℝ) * Real.sqrt (t*(L:ℝ)*strength ω r q) :=
    mul_nonneg hG hF
  have ht₂ : 0 ≤ Real.sqrt J := Real.sqrt_nonneg _
  rw [mul_assoc Packet.residueConst]
  apply (mul_le_mul_iff_of_pos_left hR).2
  nlinarith

theorem qmass {ω τ γ C r s : ℝ} (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hr : 2*τ+1 ≤ r) :
    ∃ η Cq : ℝ, 0 < η ∧ 0 < Cq ∧
      ∀ (q P L : ℕ), 0 < q → 0 < P → ∀ (m t : ℝ),
        0 ≤ m → m ≤ t → t ≤ η → ∀ (z : ℂ) (hz : ‖z‖ = 1),
        ResidueBound P (carrier (L:ℤ) (axis ω r s (m • cosine q z hz)))
          (Cq*(1+((Nat.gcd q P:ℝ)/P)*Real.sqrt (t*(L:ℝ)*strength ω r q))) := by
  obtain ⟨η,Cq,hη,hq,hbound⟩ := qmass_common h.tau h.gamma h.positive hs hr
  exact ⟨η,Cq,hη,hq,hbound h hw⟩

theorem qmass_uniform {τ γ r s : ℝ} (hτ : 1 ≤ τ) (hγ : 0 < γ)
    (hr : 2*τ+1 ≤ r) (hs : 0 ≤ s) :
    ∃ η Cq : ℝ, 0 < η ∧ 0 < Cq ∧
      ∀ {ω : ℝ}, Assumptions ω τ γ r s → ∀ (q P L : ℕ), 0 < q → 0 < P → ∀ (m t : ℝ),
        0 ≤ m → m ≤ t → t ≤ η → ∀ (z : ℂ) (hz : ‖z‖ = 1),
        ResidueBound P (carrier (L:ℤ) (axis ω r s (m • cosine q z hz)))
          (Cq*(1+((Nat.gcd q P:ℝ)/P)*Real.sqrt (t*(L:ℝ)*strength ω r q))) := by
  obtain ⟨C,hC,_,hreg⟩ := common_regime hτ hγ r
  obtain ⟨η,Cq,hη,hq,hbound⟩ := qmass_common (zero_le_one.trans hτ) hγ hC hs hr
  exact ⟨η,Cq,hη,hq,fun a => hbound (hreg a) a.irr⟩

end KAM.II.Pure



