import KAM.Supplement.BandModulated
import KAM.Supplement.BandTransfer
import KAM.Supplement.VarBounds
import KAM.III.ProfileContinuity

/-! The bounded finite-degree phase is transferred using only finitely
many rows of the true background. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile Filter
open scoped Topology

theorem band_score_tail {u : Seq} (hu : Mem 0 u) (hr : RealSeq u) (P Q L : ℕ) (I : Finset ℤ) :
    sampleScore P Q L u ≤
      (∑ i ∈ I, w i*‖carrier (L:ℤ) u ((Q:ℤ)+i*(P:ℤ))‖)+
        (Profile.mass-∑ i ∈ I, w i) := by
  let a (i : ℤ) := w i*‖carrier (L:ℤ) u ((Q:ℤ)+i*(P:ℤ))‖
  have ha : Summable a := band_sample_summable hu hr P Q L
  have ha₁ (i : ℤ) : a i ≤ w i :=
    mul_le_of_le_one_right (weight_nonneg i) (band_sample_row_unit hu hr L _)
  have h := (weight_summable.sub ha).sum_le_tsum I (fun i _ => sub_nonneg.mpr (ha₁ i))
  rw [Finset.sum_sub_distrib,weight_summable.tsum_sub ha] at h
  change (∑ i ∈ I, w i) - (∑ i ∈ I, a i) ≤ Profile.mass - (∑' i, a i) at h
  change (∑' i, a i) ≤ (∑ i ∈ I, a i) + (Profile.mass - ∑ i ∈ I, w i)
  linarith only [h]

theorem band_weight_cut {ε : ℝ} (hε : 0 < ε) :
    ∃ I : Finset ℤ, Profile.mass-(∑ i ∈ I, w i) < ε := by
  have h : HasSum w Profile.mass := weight_summable.hasSum
  obtain ⟨I,hI⟩ := (h.eventually (lt_mem_nhds (show Profile.mass-ε < Profile.mass by linarith))).exists
  refine ⟨I,?_⟩
  change Profile.mass-ε < ∑ i ∈ I, w i at hI
  linarith

theorem band_bounded_transfer {u : Seq} (hu : Mem 0 u) (hd : Mem 0 (D u))
    (hr : RealSeq u) {P : ℕ} (hP : 0 < P) (Q : ℕ) {L : ℕ} (hL : 0 < L)
    {d J : ℕ} (hJ : 0 < J) {p : Phase} (hpd : degree d p)
    (I : Finset ℤ) {η : ℝ}
    (hU : ∑ i ∈ I.biUnion (fun l => (Wiener.indices J).image (fun n => l-n)),
      ‖carrier (L:ℤ) u ((Q:ℤ)+i*(P:ℤ))‖ ≤ 1+η) :
    let v := u+conv (Newton.slope u) (phaseDisplacement P L p)
    sampleScore P Q L v ≤ (1+η)*Zd d+
      Profile.mass*(size 0 (D u)*p.cost+2*(p.cost^2+p.cost)/J)+
        (Profile.mass-∑ i ∈ I, w i) := by
  classical
  let A := Newton.slope u
  let v := u+conv A (phaseDisplacement P L p)
  let f (x : ℝ) := eval (carrier (L:ℤ) u) x
  let R (x : ℝ) := ((eval (D u) (x:ℂ)).re)*p.val ((P:ℝ)*x)
  let a (i : ℤ) := carrier (L:ℤ) u ((Q:ℤ)+i*(P:ℤ))
  let b (i : ℤ) := carrier (L:ℤ) v ((Q:ℤ)+i*(P:ℤ))
  let V := I.biUnion (fun l => (Wiener.indices J).image (fun n => l-n))
  let T := size 0 (D u)*p.cost+2*(p.cost^2+p.cost)/J
  have hA := mem_slope hd
  have hvr : RealSeq v := hr.plus ((unit_real.plus hr.differentiated).times (phaseDisplacement_real P L p))
  have hv : Mem 0 v := (hu.add (hA.product (band_phase_displacement_mem P d L p hpd) le_rfl).1).1
  have hf : Continuous f := (mem_carrier hu le_rfl _).continuous_eval le_rfl
  have hf₁ (x : ℝ) : ‖f x‖ ≤ 1 := ((carrier_axis hu hr le_rfl L).2 x).le
  have hR : Continuous R := (Complex.continuous_re.comp (hd.continuous_eval le_rfl)).mul
    (p.continuous.comp (continuous_const.mul continuous_id))
  have hR₁ (x : ℝ) : |R x| ≤ size 0 (D u)*p.cost := by
    dsimp [R]
    rw [abs_mul]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans (hd.eval_bound (by simp)))
      (p.val_bound _) (abs_nonneg _) (size_nonneg _ _)
  have hMap (x : ℝ) : eval (carrier (L:ℤ) v) x =
      f x*Complex.exp (((p.val ((P:ℝ)*x)+R x:ℝ):ℂ)*Complex.I) := by
    have he : (eval A (x:ℂ)).re*p.val ((P:ℝ)*x)=p.val ((P:ℝ)*x)+R x := by
      dsimp [A,R]
      rw [eval_slope hd (by simp),Complex.add_re,Complex.one_re,add_mul,one_mul]
    have h := band_phase_modulated_carrier hP hL p hpd hu hd hr x
    change eval (carrier (L:ℤ) v) x =
      f x*Complex.exp ((((eval A (x:ℂ)).re*p.val ((P:ℝ)*x):ℝ):ℂ)*Complex.I) at h
    rwa [he] at h
  have hCarrier {z : Seq} (hz : Mem 0 z) (i : ℤ) :
      unitCoeff (fun x => eval (carrier (L:ℤ) z) x) i = carrier (L:ℤ) z i := by
    simpa only [unitCoeff,← wave_conjugate] using (mem_carrier hz le_rfl _).fourier le_rfl i
  have hLattice (l : ℤ) (hl : l ∈ I) (n : ℤ) (hn : n ∈ Wiener.indices J) : l-n∈V :=
    Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_image.mpr ⟨n,hn,rfl⟩⟩
  have hCoeff (l : ℤ) (_hl : l∈I) :
      ‖b l-(∑ n ∈ Wiener.indices J, unitCoeff (phaseExp p) n*a (l-n))‖ ≤ T := by
    let k := (Q:ℤ)+l*(P:ℤ)
    let g := fun x => phaseExp p ((P:ℝ)*x)*f x
    have hErr := phase_error_coefficient p f R hf hR hf₁ (P:ℤ) k hR₁
    simp only [Int.cast_natCast,← hMap,hCarrier hv] at hErr
    have hTail := progression_convolution_tail p f hf hf₁ (P:ℤ) Q l hJ
    have hFourier (i : ℤ) : unitCoeff f i = carrier (L:ℤ) u i := hCarrier hu i
    simp only [Int.cast_natCast,hFourier] at hTail
    have h := norm_sub_le_norm_sub_add_norm_sub (b l) (unitCoeff g k)
      (∑ n ∈ Wiener.indices J, unitCoeff (phaseExp p) n*a (l-n))
    exact h.trans (add_le_add hErr hTail)
  have hZ : 0 ≤ Zd d := (weight_nonneg 1).trans (W_le_Zd d)
  have hCut := band_transfer_head p a b I (Wiener.indices J) V hLattice hZ
    (B_le_Zd hpd) hU hCoeff (show 0≤T by dsimp [T]; positivity [p.cost_nonneg, size_nonneg 0 (D u)])
  exact (band_score_tail hv hvr P Q L I).trans (add_le_add hCut le_rfl)

end KAM.Supplement
