import KAM.III.PairLoudClip
import KAM.III.PairQuietArith

/-! Exact observation cutoff and conversion of the smooth construction to an admissible polynomial. -/
noncomputable section
namespace KAM.III.History.Loud
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Filter Topology
open Wiener (X proj)

def LoudProduction {ω : ℝ} (_hw : Irrational ω) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∀ᶠ j in atTop, (blocks j).loud=true →
    let b := blocks j
    ∃ (f : X) (L : ℕ) (H : ℝ → ℝ) (S : Finset ℤ), ‖f‖ ≤ b.t/2 ∧
      b.cutoff < L ∧ L ≤ b.Q.curr ∧ (L:ℝ) ≤ 3*b.k ∧
      Continuous H ∧ (∀ x, H (x+1)=H x+1) ∧
      (∀ x, H (x+ω)+H (x-ω)-2*H x=Shell.realForce (Jet.unpack r f) (H x)) ∧
      (∀ i ∈ S, |(i:ℝ)-L| ≤ (L:ℝ)/10 ∧ (b.P.curr:ℤ) ∣ i) ∧
      m*(b.P.curr:ℝ)^delta ≤ (∑ i ∈ S, ‖Profile.unitCoeff (fun x : ℝ => wave (L:ℤ) (H x)) i‖)

theorem clipping_budget {p l M : ℝ} (hp : 1 ≤ p) (hl : 0 ≤ l) (hl' : l ≤ 6*p^alpha)
    (hM : 0 ≤ M) {E : ℝ} (hE : 0 ≤ E)
    (hb : E ≤ M*p^(-(36300657/7010000:ℝ))) :
    (2*l+1)*(2*Real.pi*l*E) ≤ (156*Real.pi*M)*p^(-2:ℝ) := by
  have hp' := zero_lt_one.trans_le hp
  have h₀ := Real.one_le_rpow hp (by norm_num [alpha] : (0:ℝ) ≤ alpha)
  have h₁ : 2*l+1 ≤ 13*p^alpha := by linarith only [h₀,hl']
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ 2*Real.pi))
    hb hE (by positivity)
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have heq : 13*p^alpha*(2*Real.pi*(6*p^alpha)*(M*p^(-(36300657/7010000:ℝ)))) =
      (156*Real.pi*M)*p^(alpha+alpha-(36300657/7010000:ℝ)) := by
    rw [sub_eq_add_neg,Real.rpow_add hp',Real.rpow_add hp']
    ring
  rw [heq] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by norm_num [alpha])) (by positivity))

theorem Realization.loud_certificate_of_production {ω : ℝ} {hw : Irrational ω}
    (h : Realization hw) (prod : LoudProduction hw) : LoudCertificate hw := by
  obtain ⟨m,hm,hProd⟩ := prod
  obtain ⟨C,_,_,hReg⟩ := common_regime (by norm_num : (1:ℝ)≤2) (by norm_num : (0:ℝ)<1) r
  have reg := hReg h.data
  obtain ⟨t₀,U,D,ht₀,hU,hD,hrec⟩ := history_recovery_of_certificates hw h.initial h.recurrence h.before
  obtain ⟨A,B,hA,hB,hScale⟩ := radius_tail_scales hw h.initial h.recurrence h.before
  let M := (allCost 2 1 r 0*max 1 (gainCost r*Real.sqrt 8))*B
  have hM : 0 ≤ M := by
    unfold M
    exact mul_nonneg (mul_nonneg (allCost_pos _ _ _ _).le ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _))) hB.le
  have ht := blocks_t_zero.eventually (gt_mem_nhds (Shell.small_pos 2 reg.positive r))
  have hδ : 0 ≤ delta := by norm_num [delta,alpha]
  have heps : ∀ᶠ j in atTop, (156*Real.pi*M)*((blocks j).P.curr:ℝ)^(-2:ℝ) ≤ m/2 := by
    have hh := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp blocks_P_tendsto).const_mul (156*Real.pi*M)
    simp only [mul_zero] at hh
    exact (hh.eventually (gt_mem_nhds (show 0 < m/2 by positivity))).mono (fun _ hj => hj.le)
  refine ⟨m/2,by positivity,?_⟩
  filter_upwards [hProd,hrec,hScale,cubic_bracket_eventually,ht,heps] with j hF hR hS hg ht he
  intro hq
  let b := blocks j
  let N := b.cutoff
  let p := (b.P.curr:ℝ)
  let w := window hw N
  obtain ⟨f,L,H,S,hf,hN,hQ,hL,hC,hP,hE,hRows,hMass⟩ := hF hq
  have hw0 := history_window hw h.recurrence h.before j
    (by rw [b.cutoff_succ]; exact hg.1) (by rw [b.cutoff_succ]; exact hg.2)
  have hwP : w.P=b.P.curr := (congrArg CF.Pair.q hw0).trans (h.P j).symm
  have hwQ : w.Q=b.Q.curr := (congrArg CF.Pair.Q hw0).trans (h.Q j).symm
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have ht' : 0 < b.t := Real.rpow_pos_of_pos (zero_lt_one.trans_le hp) _
  have hf' : ‖f‖ ≤ b.t := hf.trans (by linarith only [ht'])
  have hc := clipped_mass (N:=N) h.data reg ht' ht.le hf' hRows
  have hMass' : m*p^delta ≤ (∑ i ∈ S, ‖carrier (L:ℤ) (axis ω r 0 f) i‖) := by
    simp_rw [genuine_coeff h.data reg (hf'.trans ht.le) hC hP hE]
    exact hMass
  let E := actualB ω r 0 N (fun _ => True) b.t
  have hEn : 0 ≤ E := (norm_nonneg _).trans (actual_error (N:=N) h.data reg ht' ht.le hf')
  have hEu : E ≤ M*p^(-(36300657/7010000:ℝ)) := by
    obtain ⟨_,_,hu,_,_⟩ := hR N b.cutoff_succ
    exact hu.trans ((mul_le_mul_of_nonneg_left hS.2.2.2 (by
      exact mul_nonneg (allCost_pos ..).le (zero_le_one.trans (le_max_left _ _)))).trans_eq (by unfold M; ring))
  have hL' : (L:ℝ) ≤ 6*p^alpha := by
    exact hL.trans ((mul_le_mul_of_nonneg_left b.k_bounds.2 (by norm_num)).trans_eq (by unfold kStar; ring))
  have hcount := central_card (fun i hi => (hRows i hi).1)
  have hfee := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount)
    (show 0 ≤ 2*Real.pi*L*E by positivity)).trans
    ((by
      push_cast
      exact clipping_budget hp (Nat.cast_nonneg L) hL' hM hEn hEu :
      ((2*L+1:ℕ):ℝ)*(2*Real.pi*L*E) ≤ (156*Real.pi*M)*p^(-2:ℝ)).trans he)
  have hm' : m/2 ≤ (m/2)*p^delta := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hp hδ)
  refine ⟨proj N f,L,Wiener.proj_idem _ _,(Wiener.proj_norm _ _).trans hf,hN,hQ.trans_eq hwQ.symm,hL,?_⟩
  rw [hwP]
  linarith only [hMass'.trans hc,hfee,hm']

end KAM.III.History.Loud
