import KAM.III.PairLoudCellPlateau

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter Set Finset MeasureTheory KAM.II.Packet KAM.I.Strip

namespace CellIndex
variable {ω A : ℝ} {hw : Irrational ω}

theorem eventual_by_cell {P : CellIndex hw A → Prop} (h : ∀ᶠ c in lfilter hw A, P c) :
    ∀ᶠ i in ProfileIndex.scales hw A, ∀ n : ℤ, P ⟨i,n⟩ :=
  ((Filter.eventually_comap.mp h).mono fun _ hi _n => hi _ rfl)

end CellIndex

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

abbrev U (i : ProfileIndex hw A) : ℕ := (blocks i.j).U.curr

def cellFamily (i : ProfileIndex hw A) (n : ℕ) := (CellIndex.mk i (n:ℤ)).cellAmp
def cellOffset (i : ProfileIndex hw A) (n : ℕ) := (CellIndex.mk i (n:ℤ)).xShift
def alignedAmplitude (i : ProfileIndex hw A) : ℝ → ℂ := averagedCell (U:=i.U) i.cellFamily

def switchPairs (s : Fin 4) : ℝ×ℝ := ![(0,0),(1,0),(0,1),(1,1)] s
def rowCoeffs (i : ProfileIndex hw A) (s : Fin 4) (l : ℤ) : ℂ :=
  Profile.unitCoeff (fun x => wave (i.lift.L:ℤ) (i.H (switchPairs s).1 (switchPairs s).2 x)) (l*i.p.cells.P)

theorem row_alternates (i : ProfileIndex hw A) (l : ℤ) (hc : ∀ s : Fin 4, Continuous (i.H (switchPairs s).1 (switchPairs s).2)) :
    i.rowCoeffs 0 l-i.rowCoeffs 1 l-i.rowCoeffs 2 l+i.rowCoeffs 3 l=
      ∫ x in (0:ℝ)..1, i.rowIntegrand l x := by
  have hWave (j : ℤ) (x : ℝ) : wave j x=waveR ((j:ℝ)*x) := by
    unfold waveR wave mode
    congr 1
    push_cast
    ring
  have hCont (s : Fin 4) :
      Continuous (fun x => waveR (i.p.tune.L*i.H (switchPairs s).1 (switchPairs s).2 x)*waveR (-(l:ℝ)*i.p.cells.P*x)) :=
    (waveR_smooth.continuous.comp (continuous_const.mul (hc s))).mul
      (waveR_smooth.continuous.comp (continuous_const.mul continuous_id))
  have hRow (s : Fin 4) : i.rowCoeffs s l =
      ∫ x in (0:ℝ)..1, waveR (i.p.tune.L*i.H (switchPairs s).1 (switchPairs s).2 x)*
        waveR (-(l:ℝ)*i.p.cells.P*x) := by
    unfold rowCoeffs Profile.unitCoeff
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [hWave,hWave,Int.cast_neg,Int.cast_mul,neg_mul]
    rw [Int.cast_natCast,i.lift.lnum]
    simp only [neg_mul]
  simp only [hRow]
  have hInt (s : Fin 4) :
      IntervalIntegrable (fun x : ℝ => waveR (i.p.tune.L*i.H (switchPairs s).1 (switchPairs s).2 x)*
        waveR (-(l:ℝ)*i.p.cells.P*x)) volume 0 1 := (hCont s).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (hInt 0) (hInt 1),
    ← intervalIntegral.integral_sub ((hInt 0).sub (hInt 1)) (hInt 2),
    ← intervalIntegral.integral_add (((hInt 0).sub (hInt 1)).sub (hInt 2)) (hInt 3)]
  congr 1
  funext x
  have hs₀ : switchPairs 0 = (0,0) := rfl
  have hs₁ : switchPairs 1 = (1,0) := rfl
  have hs₂ : switchPairs 2 = (0,1) := rfl
  have hs₃ : switchPairs 3 = (1,1) := rfl
  unfold rowIntegrand alternating
  simp only [hs₀,hs₁,hs₂,hs₃]
  ring

theorem H_continuous_eventually (h : Realization hw) (hA : 1 ≤ A) :
    ∀ᶠ i : ProfileIndex hw A in scales hw A,
      ∀ s : Fin 4, Continuous (i.H (switchPairs s).1 (switchPairs s).2) := by
  apply Filter.eventually_all.mpr
  intro s
  obtain ⟨B,hB,hJ⟩ := combined_power h hA (switchPairs s).1 (switchPairs s).2 0
  filter_upwards [hJ] with i hi
  have hf := continuous_iff_continuousAt.mpr fun x => (i.p.fastLift_deriv x).continuousAt
  have hPath : Continuous (i.p.anglePath) := continuous_pi fun j => continuous_const.mul continuous_id
  rw [show i.H (switchPairs s).1 (switchPairs s).2 = fun x => i.p.fastLift smoothShapes x+
      i.combined (switchPairs s).1 (switchPairs s).2 (i.p.anglePath (i.p.fastLift smoothShapes x)) from
    funext (i.combined_trace (switchPairs s).1 (switchPairs s).2)]
  exact hf.add (hi.1.continuous.comp (hPath.comp hf))

theorem aligned_exact (i : ProfileIndex hw A) (hC : i.CellSmall)
    (he : ∀ s, i.fastInv s+i.fast (i.fastInv s)=s)
    (hsmall : ∀ x, |deriv i.fast x| ≤ 1/2) (hD : i.p.shiftD≠0)
    (hc : ∀ s : Fin 4, Continuous (i.H (switchPairs s).1 (switchPairs s).2))
    (ha : ∀ n < i.U, Continuous (i.cellFamily n))
    (l : ℤ) :
    i.rowCoeffs 0 l-i.rowCoeffs 1 l-i.rowCoeffs 2 l+i.rowCoeffs 3 l =
      ∫ y, i.alignedAmplitude y*waveR (phase i.p.tune.U i.p.tune.L i.p.eta i.p.cells.P l y) := by
  have hU : 0 < i.U := (blocks i.j).U_valid.1.trans_le (blocks i.j).U_valid.2
  let φ := phase i.p.tune.U i.p.tune.L i.p.eta i.p.cells.P l
  have hSupp (n : ℕ) : ∀ y ∉ Ioc (i.cellOffset n) (1+i.cellOffset n), i.cellFamily n y=0 := by
    intro y hY
    by_contra hn
    exact hY (CellIndex.cellAmp_relative_support hn)
  have hContφ : Continuous (fun y => waveR (φ y)) := waveR_smooth.continuous.comp
    (by unfold φ phase; fun_prop)
  have hInt (n : ℕ) (hn : n < i.U) : Integrable (fun y => i.cellFamily n y*waveR (φ y)) := by
    have hSubset : Function.support (fun y => i.cellFamily n y*waveR (φ y)) ⊆
        Icc (i.cellOffset n) (1+i.cellOffset n) := by
      intro x hx
      have h : i.cellFamily n x≠0 := by
        intro h
        exact hx (by simp [h])
      exact ⟨(CellIndex.cellAmp_relative_support h).1.le,(CellIndex.cellAmp_relative_support h).2⟩
    exact ((ha n hn).mul hContφ).integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hSubset isClosed_Icc))
  have hF : Continuous (i.rowIntegrand l) := by
    unfold rowIntegrand alternating
    exact ((((waveR_smooth.continuous.comp (continuous_const.mul (hc 0))).sub
      (waveR_smooth.continuous.comp (continuous_const.mul (hc 1)))).sub
      (waveR_smooth.continuous.comp (continuous_const.mul (hc 2)))).add
      (waveR_smooth.continuous.comp (continuous_const.mul (hc 3)))) |>.mul
      (waveR_smooth.continuous.comp (continuous_const.mul continuous_id))
  have hEq (n : ℕ) (_ : n < i.U) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :=
    (CellIndex.mk i (n:ℤ)).cell_phase_integrand hC he hsmall hD l ht
  have h := cell_phase_average hU hF i.cellFamily i.cellOffset φ hInt (fun n _ => hSupp n)
    (fun n hn t ht => by
      have heq := hEq n hn t ht
      change i.rowIntegrand l (((n:ℝ)+t)/(i.U:ℝ)) =
        i.cellFamily n (t+i.cellOffset n)*waveR (φ (t+i.cellOffset n))
      simpa only [CellIndex.physicalSample,CellIndex.u,CellIndex.p,Int.cast_natCast,
        cellFamily,cellOffset,φ] using heq)
  rw [i.row_alternates l hc,h,← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change (i.U:ℝ)⁻¹ • ((∑ n ∈ range i.U, i.cellFamily n y)*waveR (φ y)) =
      ((i.U:ℝ)⁻¹ • (∑ n ∈ range i.U, i.cellFamily n y))*waveR (φ y)
    exact (smul_mul_assoc _ _ _).symm

end ProfileIndex
end KAM.III.History.LoudPhase
