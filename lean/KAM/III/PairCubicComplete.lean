import KAM.III.PairLoudForceFinal
import KAM.III.PairQuietComplete

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II Filter LoudPhase

theorem Realization.loud_production {ω : ℝ} {hw : Irrational ω} (h : Realization hw) :
    Loud.LoudProduction hw := by
  obtain ⟨A,hA,hforce⟩ := ProfileIndex.force_for_all_switches h
  obtain ⟨m,hm,hMass⟩ := ProfileIndex.loud_mass_eventually h hA
  have hF := Filter.eventually_comap.mp hforce
  have hM := Filter.eventually_comap.mp hMass
  refine ⟨m,hm,?_⟩
  filter_upwards [hF,hM,block_lift_eventually h A hA] with j hF hM hlift hq
  obtain ⟨p⟩ := hlift hq
  let i : ProfileIndex hw A := ⟨j,hq,p⟩
  obtain ⟨s,S,hBand,hMass⟩ := hM i rfl
  obtain ⟨f,hNorm,hCont,hPeriodic,hIdentity⟩ := hF i rfl s
  have hN : (blocks j).cutoff < i.lift.L :=
    (Nat.lt_of_succ_le (blocks j).cutoff_succ.le).trans i.lift.lowu
  exact ⟨f,i.lift.L,i.H (ProfileIndex.switchPairs s).1 (ProfileIndex.switchPairs s).2,S,hNorm,
    hN,i.lift.beforeQ.le,i.lift.highu.le,hCont,hPeriodic,hIdentity,hBand,hMass⟩

theorem Realization.loud_certificate {ω : ℝ} {hw : Irrational ω} (h : Realization hw) :
    LoudCertificate hw :=
  Loud.Realization.loud_certificate_of_production h h.loud_production

/-- The genuine high and quiet subsequences use one rotation and one cutoff sequence. -/
theorem Realization.two_histories {ω : ℝ} {hw : Irrational ω} (h : Realization hw) :
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ j in atTop,
      let b := blocks j
      let k := b.cutoff
      let z := b.t*rho ω r k
      z ≤ A*actualJ ω r 0 k (Sparse 1) b.t ∧
        actualJ ω r 0 k (Sparse 1) b.t ≤ actualB ω r 0 k (Sparse 1) b.t ∧
        actualB ω r 0 k (Sparse 1) b.t ≤ B*z) ∧
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ j in atTop,
      let b := blocks j
      let k := b.cutoff
      let z := b.t*rho ω r k*(if b.loud then (b.P.curr:ℝ)^delta else 1)
      z ≤ A*actualJ ω r 0 k (fun _ => True) b.t ∧
        actualJ ω r 0 k (fun _ => True) b.t ≤ actualB ω r 0 k (fun _ => True) b.t ∧
        actualB ω r 0 k (fun _ => True) b.t ≤ B*z) := by
  obtain ⟨C,_,_,hReg⟩ := common_regime (by norm_num : (1:ℝ)≤2) (by norm_num : (0:ℝ)<1) r
  exact two_histories_of_certificates hw h.initial h.recurrence h.before
    (h.quiet_certificate (hReg h.data)) h.loud_certificate

/-- Existence form of the pair of history-dependent sharp laws. -/
theorem two_histories :
    ∃ ω : ℝ, ∃ hw : Irrational ω, Realization hw ∧
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ j in atTop,
      let b := blocks j
      let k := b.cutoff
      let z := b.t*rho ω r k
      z ≤ A*actualJ ω r 0 k (Sparse 1) b.t ∧
        actualJ ω r 0 k (Sparse 1) b.t ≤ actualB ω r 0 k (Sparse 1) b.t ∧
        actualB ω r 0 k (Sparse 1) b.t ≤ B*z) ∧
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ j in atTop,
      let b := blocks j
      let k := b.cutoff
      let z := b.t*rho ω r k*(if b.loud then (b.P.curr:ℝ)^delta else 1)
      z ≤ A*actualJ ω r 0 k (fun _ => True) b.t ∧
        actualJ ω r 0 k (fun _ => True) b.t ≤ actualB ω r 0 k (fun _ => True) b.t ∧
        actualB ω r 0 k (fun _ => True) b.t ≤ B*z) := by
  obtain ⟨ω,hw,h⟩ := realized
  exact ⟨ω,hw,h,h.two_histories⟩

end KAM.III.History
