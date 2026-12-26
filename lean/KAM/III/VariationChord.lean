import KAM.III.RotationTail
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A Fourier series for the logarithmic slope and its chord difference.
The logarithm is expanded in the strip Wiener algebra where the actual
slope differs from one by at most 1/16. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton
open Wiener (X)

def logSlopeTerm (u : Strip.Seq) (n : ℕ) : Strip.Seq :=
  (-((n:ℂ)+1)⁻¹) • power (-D u) (n+1)

def logSlopeSeries (u : Strip.Seq) : Strip.Seq := series (logSlopeTerm u)

theorem logSlopeSeries_spec {ρ : ℝ} {u : Strip.Seq} (hρ : 0 ≤ ρ)
    (hu : Mem ρ (D u)) (hsize : size ρ (D u) ≤ 1/16) (hr : RealSeq u) :
    Mem ρ (logSlopeSeries u) ∧ size ρ (logSlopeSeries u) ≤ 1 ∧
      ∀ x : ℝ, eval (logSlopeSeries u) x = (logSlope u x:ℂ) := by
  have hp (n : ℕ) := hu.neg.power_bound hρ (n+1)
  have ht (n : ℕ) := (hp n).1.scale (-((n:ℂ)+1)⁻¹)
  have hn (n : ℕ) : ‖-((n:ℂ)+1)⁻¹‖ ≤ 1 := by
    rw [norm_neg,norm_inv,← Nat.cast_succ,norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.succ_pos n))
  have hb (n : ℕ) : size ρ (logSlopeTerm u n) ≤ (1/2:ℝ)^(n+1) := by
    rw [logSlopeTerm,(ht n).2]
    refine (mul_le_of_le_one_left (size_nonneg _ _) (hn n)).trans ((hp n).2.trans ?_)
    rw [size_neg]
    exact pow_le_pow_left₀ (size_nonneg _ _) (hsize.trans (by norm_num)) _
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hg' : Summable (fun n : ℕ => (1/2:ℝ)^(n+1)) := (summable_nat_add_iff 1).2 hg
  have hs := Summable.of_nonneg_of_le (fun n => size_nonneg ρ (logSlopeTerm u n)) hb hg'
  have hmem (n : ℕ) : Mem ρ (logSlopeTerm u n) := (ht n).1
  obtain ⟨hm,hm'⟩ := series_bound hmem hs
  refine ⟨hm,hm'.trans ((hs.tsum_le_tsum hb hg').trans_eq ?_),?_⟩
  · simp_rw [pow_succ]
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · intro x
    have hx : |(x:ℂ).im| ≤ ρ := by simpa using hρ
    have hq := eval_series hmem hs hx
    change eval (logSlopeSeries u) x = _ at hq
    rw [hq]
    let z := (eval (D u) x).re
    have hz : |z| < 1 := ((Complex.abs_re_le_norm _).trans
      ((hu.eval_bound hx).trans hsize)).trans_lt (by norm_num)
    have hsum := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -z) (by simpa using hz)).mul_left (-1)
    have he (n : ℕ) : eval (logSlopeTerm u n) x = ((-1*((-z)^(n+1)/(n+1)):ℝ):ℂ) := by
      rw [logSlopeTerm,eval_scale,hu.neg.eval_power hx,eval_neg,← hr.differentiated.eval_real x]
      push_cast
      dsimp [z]
      ring
    simp_rw [he]
    have hh := (hsum.map Complex.ofRealCLM Complex.ofRealCLM.continuous).tsum_eq
    simpa [logSlope,physicalSlope,z,add_comm,Function.comp_apply] using hh

def chordLog (u : Strip.Seq) (δ x : ℝ) : ℝ :=
  (logSlope u (x+δ)-logSlope u x)/δ

def chordCurvature (u : Strip.Seq) (δ x : ℝ) : ℝ :=
  (logCurvature u (x+δ)-logCurvature u x)/δ

def chordSeries (u : Strip.Seq) (δ B : ℝ) : Strip.Seq :=
  ((δ:ℂ)⁻¹) • (translate δ (logSlopeSeries u)-logSlopeSeries u) - (B:ℂ) • unit

theorem chordSeries_spec {ρ : ℝ} {u : Strip.Seq} (hρ : 0 ≤ ρ)
    (hu : Mem ρ (D u)) (hsize : size ρ (D u) ≤ 1/16) (hr : RealSeq u)
    (δ B : ℝ) :
    Mem ρ (chordSeries u δ B) ∧ size ρ (chordSeries u δ B) ≤ 2*|δ|⁻¹+|B| ∧
      ∀ x : ℝ, eval (chordSeries u δ B) x = ((chordLog u δ x-B:ℝ):ℂ) := by
  obtain ⟨hm,hm',he⟩ := logSlopeSeries_spec hρ hu hsize hr
  obtain ⟨ht,ht'⟩ := hm.translate_bound δ
  obtain ⟨hs,hs'⟩ := ht.sub hm
  obtain ⟨ha,ha'⟩ := hs.scale ((δ:ℂ)⁻¹)
  obtain ⟨hb,hb'⟩ := (unit_mem ρ).scale (B:ℂ)
  have hd : size ρ (translate δ (logSlopeSeries u)-logSlopeSeries u) ≤ 2 := by
    rw [ht'] at hs'
    exact hs'.trans (by linarith)
  obtain ⟨hc,hc'⟩ := ha.sub hb
  refine ⟨hc,hc'.trans ?_,?_⟩
  · rw [ha',hb',unit_size,mul_one,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact add_le_add_left (by simpa [mul_comm] using
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ |δ|⁻¹)) _
  · intro x
    have hx : |(x:ℂ).im| ≤ ρ := by simpa using hρ
    rw [chordSeries,ha.eval_sub hb hx,eval_scale,eval_scale,eval_unit,mul_one,
      ht.eval_sub hm hx,eval_translate,← Complex.ofReal_add,he,he]
    push_cast
    simp [chordLog,div_eq_inv_mul]

theorem chordLog_hasDeriv {ω ρ : ℝ} {F u : Strip.Seq}
    (h : Solution ω ρ F u) (hρ : 0 < ρ) (δ x : ℝ) :
    HasDerivAt (chordLog u δ) (chordCurvature u δ x) x := by
  have hx := (logSlope_hasDeriv h hρ (x+δ)).comp x ((hasDerivAt_id x).add_const δ)
  simpa [chordLog,chordCurvature] using!
    (hx.sub (logSlope_hasDeriv h hρ x)).div_const δ

end KAM.III


