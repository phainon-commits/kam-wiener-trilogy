import KAM.III.RationalArcKernel
import KAM.III.CellPlan
import KAM.III.RationalIntegratedGoal

noncomputable section
namespace KAM.III
open KAM.I.Strip MeasureTheory Set Finset

def rationalChunkKernel {U : ℕ} (J : Cells.Chunk U) (a F : ℝ → ℝ)
    (v Jt Jd : Seq) (L : ℝ) (P ν : ℕ) (C w z : ℝ) : ℂ :=
  ∑ j ∈ Cells.nearby P U ν C w, ∑ n ∈ Cells.pairs J.members ν,
    rationalNearKernel J.arc a F v Jt Jd L ν n (Cells.shift P U ν j) z

theorem rational_chunk_field {U : ℕ} (J : Cells.Chunk U) {a F : ℝ → ℝ}
    {v Jt Jd : Seq} (L : ℝ) (P ν : ℕ) (C w : ℝ) (hU : 0 < U)
    (ha : Continuous a) (haB : ∀ x, |a x| ≤ 1) (hF : Continuous F)
    (hv : Continuous (value v)) (ht : Continuous (value Jt)) (hd : Continuous (value Jd)) :
    Cells.Field (rationalChunkKernel J a F v Jt Jd L P ν C w) :=
  Cells.Field.total fun _j _ => Cells.Field.total fun n _ =>
    rationalNearKernel_field J.arc L ν n (Cells.shift P U ν _j) hU ha haB hF hv ht hd

theorem rational_chunk_exact {U : ℕ} (J : Cells.Chunk U) {a F : ℝ → ℝ}
    {v Jt Jd : Seq} (L : ℝ) (P ν : ℕ) (C w : ℝ) (hU : 0 < U)
    (per : Function.Periodic (value v) (1/(U:ℝ)))
    (ha : Continuous a) (haB : ∀ x, |a x| ≤ 1) (hF : Continuous F)
    (hv : Continuous (value v)) (ht : Continuous (value Jt)) (hd : Continuous (value Jd)) :
    (∑ j ∈ Cells.nearby P U ν C w, ∑ n ∈ Cells.pairs J.members ν,
      J.arc.integral (fun x => a ((U:ℝ)*x)) (rationalCarrier F v Jt Jd L) P ν j n) =
    ∫ z in (0:ℝ)..1, rationalChunkKernel J a F v Jt Jd L P ν C w z := by
  classical
  let K j n := rationalNearKernel J.arc a F v Jt Jd L ν n (Cells.shift P U ν j)
  have hK j n : Cells.Field (K j n) :=
    rationalNearKernel_field J.arc L ν n (Cells.shift P U ν j) hU ha haB hF hv ht hd
  unfold rationalChunkKernel
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (Cells.Field.total fun n _ => hK j n).integrate _ _)]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hK j n).integrate _ _)]
  exact sum_congr rfl fun n _ => rational_arc_integral_exact hU per J.arc ν j n L

theorem rational_part_insert {ι : Type*} {U P D : ℕ} {w C L C₀ C₁ : ℝ}
    (T : Finset ι) (J : ι → Cells.Chunk U) {a F : ℝ → ℝ} {v Jt Jd : Seq}
    (hU : 0 < U) (hD : 0 < D) (hP : 1 ≤ (P:ℝ)) (hC₀ : 0 ≤ C₀)
    (per : Function.Periodic (value v) (1/(U:ℝ)))
    (ha : Continuous a) (haB : ∀ x, |a x| ≤ 1) (hF : Continuous F)
    (hv : Continuous (value v)) (ht : Continuous (value Jt)) (hd : Continuous (value Jd))
    (f : ℕ → ι → ℝ → ℂ) (err : ℕ → ℝ)
    (hInt : ∀ ν ∈ Finset.Ico 1 D, ∀ i ∈ T, IntervalIntegrable (f ν i) volume 0 1)
    (hInsert : ∀ ν ∈ Finset.Ico 1 D,
      (∑ i ∈ T, ‖∫ z in (0:ℝ)..1, (rationalChunkKernel (J i) a F v Jt Jd L P ν C w z-f ν i z)‖) ≤ err ν)
    (hErr : (∑ ν ∈ Finset.Ico 1 D, err ν)/(D:ℝ) ≤ C₀*(P:ℝ)^(-w-0.00012))
    (hGroups : ∀ z ∈ Icc (0:ℝ) 1,
      (∑ ν ∈ Finset.Ico 1 D, ∑ i ∈ T, ‖f ν i z‖)/(D:ℝ) ≤ C₁*(P:ℝ)^(-w-0.00008)) :
    Cells.part T J (fun x => a ((U:ℝ)*x)) (rationalCarrier F v Jt Jd L) P D C w ≤
      (C₀+C₁)*(P:ℝ)^(-w-0.00008) := by
  let R ν := Cells.nearSum T J (fun x => a ((U:ℝ)*x)) (rationalCarrier F v Jt Jd L) P ν C w
  have hP₀ : (P:ℝ) ≠ 0 := by positivity
  have hc ν : (P:ℝ)*(R ν/(P:ℝ))=R ν := mul_div_cancel₀ _ hP₀
  have hCorr ν (hν : ν ∈ Finset.Ico 1 D) :
      R ν ≤ err ν+∑ i ∈ T, ‖∫ z in (0:ℝ)..1, f ν i z‖ := by
    unfold R Cells.nearSum
    let E i := ‖∫ z in (0:ℝ)..1, (rationalChunkKernel (J i) a F v Jt Jd L P ν C w z-f ν i z)‖
    let Q i := ‖∫ z in (0:ℝ)..1, f ν i z‖
    refine le_trans (sum_le_sum (g := fun i => E i+Q i) (fun i hi => ?_)) ?_
    · rw [rational_chunk_exact (J i) L P ν C w hU per ha haB hF hv ht hd]
      have hK := (rational_chunk_field (J i) L P ν C w hU ha haB hF hv ht hd).integrate 0 1
      dsimp only [E,Q]
      rw [intervalIntegral.integral_sub hK (hInt ν hν i hi)]
      exact norm_le_norm_sub_add _ _
    · rw [sum_add_distrib]
      exact add_le_add (hInsert ν hν) le_rfl
  have hf := paper_goal_integrated hD hP hC₀ (Finset.Ico 1 D) (fun _ => T) f
    (fun ν => R ν/(P:ℝ)) err hInt (fun ν hν => by rw [hc]; exact hCorr ν hν) hErr hGroups
  simpa only [hc,Cells.part,R] using hf

end KAM.III
