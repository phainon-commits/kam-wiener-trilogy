import KAM.Supplement.VarLaurent
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
namespace KAM.Supplement

open KAM.I.Strip KAM.III.Profile Filter MeasureTheory
open scoped Topology

def varTrace {ι : Type*} (F : (ι → ℝ) → ℂ) (r : ι → ℤ) (x : ℝ) : ℂ :=
  F (fun i => (r i:ℝ)*x)

def varOffset {ι : Type*} (F : (ι → ℝ) → ℂ) (r u : ι → ℤ) (x y : ℝ) : ℂ :=
  F (fun i => (r i:ℝ)*x+(u i:ℝ)*y)

def varAverage {ι : Type*} (F : (ι → ℝ) → ℂ) (r u : ι → ℤ) (x : ℝ) : ℂ :=
  ∫ y in (0:ℝ)..1, varOffset F r u x y

theorem varTrace_continuous {ι : Type*} {F : (ι → ℝ) → ℂ} (hF : Continuous F)
    (r : ι → ℤ) : Continuous (varTrace F r) :=
  hF.comp (continuous_pi fun _ => continuous_const.mul continuous_id)

theorem varOffset_continuous {ι : Type*} {F : (ι → ℝ) → ℂ} (hF : Continuous F)
    (r u : ι → ℤ) : Continuous (fun z : ℝ × ℝ => varOffset F r u z.1 z.2) :=
  hF.comp (continuous_pi fun _ => (continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd))

theorem varAverage_continuous {ι : Type*} {F : (ι → ℝ) → ℂ} (hF : Continuous F)
    (r u : ι → ℤ) : Continuous (varAverage F r u) := by
  unfold varAverage
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact varOffset_continuous hF r u

theorem varAverage_perturb {ι : Type*} {F G : (ι → ℝ) → ℂ} {ε : ℝ}
    (h : ∀ x, ‖F x-G x‖ ≤ ε) (hF : Continuous F) (hG : Continuous G)
    (r u : ι → ℤ) (x : ℝ) :
    ‖varAverage F r u x-varAverage G r u x‖ ≤ ε := by
  unfold varAverage
  have h₁ : Continuous (varOffset F r u x) :=
    (varOffset_continuous hF r u).comp (continuous_const.prodMk continuous_id)
  have h₂ : Continuous (varOffset G r u x) :=
    (varOffset_continuous hG r u).comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  simpa only [sub_zero,abs_one,mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
      (f:=fun y => varOffset F r u x y-varOffset G r u x y) (C:=ε)
      (fun y _ => h _))

theorem varLaurent_continuous {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → ℂ} (h : VarLaurent F) : Continuous F := by
  obtain ⟨n,c,k,hF⟩ := h
  rw [show F = (fun x => ∑ l, c l * varChar (k l) x) from funext hF]
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (varChar_continuous _))

theorem varCoeff_finite_waves {I : Type*} [Fintype I] (c : I → ℂ) (k : I → ℤ) (j : ℤ) :
    unitCoeff (fun x => ∑ i, c i * wave (k i) x) j =
      ∑ i, if k i=j then c i else 0 := by
  classical
  unfold unitCoeff
  simp only [Finset.sum_mul,mul_assoc,← wave_add]
  rw [intervalIntegral.integral_finsetSum (f := fun i (x:ℝ) => c i * wave (k i + -j) x)
    (fun i _ => (continuous_const.mul (wave_continuous (k i + -j))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,integral_wave]
  by_cases h : k i=j
  · simp [h]
  · have hn : k i + -j ≠ 0 := by omega
    simp [h,hn]

theorem varTrace_coeff {ι I : Type*} [Fintype ι] [Fintype I]
    {F : (ι → ℝ) → ℂ} (c : I → ℂ) (k : I → ι → ℤ)
    (hF : ∀ x, F x = ∑ l, c l * varChar (k l) x) (r : ι → ℤ) (j : ℤ) :
    unitCoeff (varTrace F r) j = ∑ i, if varDot (k i) r = j then c i else 0 := by
  classical
  have he : varTrace F r = fun x : ℝ => ∑ l, c l * wave (varDot (k l) r) x := by
    funext x
    simp [varTrace,hF,varChar_line]
  rw [he,varCoeff_finite_waves]

theorem varAverage_coeff {ι I : Type*} [Fintype ι] [Fintype I]
    {F : (ι → ℝ) → ℂ} (c : I → ℂ) (k : I → ι → ℤ)
    (hF : ∀ x, F x = ∑ l, c l * varChar (k l) x) (r u : ι → ℤ) (j : ℤ) :
    unitCoeff (varAverage F r u) j =
      ∑ i, if varDot (k i) r = j ∧ varDot (k i) u = 0 then c i else 0 := by
  classical
  have he : varAverage F r u = fun x : ℝ =>
      ∑ l, (if varDot (k l) u=0 then c l else 0) * wave (varDot (k l) r) x := by
    funext x
    unfold varAverage varOffset
    simp only [hF,varChar_lines,← mul_assoc]
    rw [intervalIntegral.integral_finsetSum (f := fun i (y:ℝ) =>
      (c i * wave (varDot (k i) r) x) * wave (varDot (k i) u) y)
      (fun i _ => (continuous_const.mul (wave_continuous (varDot (k i) u))).intervalIntegrable _ _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul,integral_wave]
    split <;> simp
  rw [he,varCoeff_finite_waves]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : varDot (k i) r = j <;> simp [h]

theorem varDot_sub_right {ι : Type*} [Fintype ι] (k r u : ι → ℤ) :
    varDot k (r-u) = varDot k r - varDot k u := by
  simp [varDot,mul_sub,Finset.sum_sub_distrib]

theorem varLaurent_eventual_coeff {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → ℂ} (hF : VarLaurent F) (r : ℕ → ι → ℤ) (n₀ : ℕ)
    (hr : ∀ᶠ n in atTop, ∀ k ∈ varStable r, varDot k (r n) = varDot k (r n₀))
    (hEsc : ∀ k, k ∈ varStable r ∨ varEscapes (fun n => varDot k (r n))) (j : ℤ) :
    ∀ᶠ n in atTop, unitCoeff (varTrace F (r n)) j =
      unitCoeff (varAverage F (r n₀) (r n-r n₀)) j := by
  classical
  obtain ⟨l,c,k,hK⟩ := hF
  have hn (i : Fin l) : ∀ᶠ n in atTop,
      (if varDot (k i) (r n)=j then c i else 0) =
      (if varDot (k i) (r n₀)=j ∧ varDot (k i) (r n-r n₀)=0 then c i else 0) := by
    rcases hEsc (k i) with h|h
    · filter_upwards [hr] with n hn
      simp [varDot_sub_right,hn _ h]
    · filter_upwards [h j,h (varDot (k i) (r n₀))] with n h₁ h₂
      change varDot (k i) (r n) ≠ j at h₁
      change varDot (k i) (r n) ≠ varDot (k i) (r n₀) at h₂
      simp [varDot_sub_right,sub_eq_zero,h₁,h₂]
  have hAll := (eventually_all_finset (Finset.univ : Finset (Fin l))).2
    (fun i _ => hn i)
  filter_upwards [hAll] with n hn'
  rw [varTrace_coeff c k hK,varAverage_coeff c k hK]
  exact Finset.sum_congr rfl hn'

theorem varAverage_coeff_tendsto {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → ℂ} (hF : Continuous F)
    (hApp : ∀ ε > 0, ∃ G, VarLaurent G ∧ ∀ x, ‖F x-G x‖ ≤ ε)
    (r : ℕ → ι → ℤ) (n₀ : ℕ)
    (hr : ∀ᶠ n in atTop, ∀ k ∈ varStable r, varDot k (r n) = varDot k (r n₀))
    (hEsc : ∀ k, k ∈ varStable r ∨ varEscapes (fun n => varDot k (r n))) (j : ℤ) :
    Tendsto (fun n => unitCoeff (varTrace F (r n)) j -
      unitCoeff (varAverage F (r n₀) (r n-r n₀)) j) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨G,hG,hFG⟩ := hApp (ε/3) (by positivity)
  have hGc := varLaurent_continuous hG
  filter_upwards [varLaurent_eventual_coeff hG r n₀ hr hEsc j] with n hn
  have h₁ := coeff_perturb (varTrace_continuous hF (r n))
    (varTrace_continuous hGc (r n)) (ε/3) (fun _ => hFG _) j
  have h₂ := coeff_perturb (varAverage_continuous hF (r n₀) (r n-r n₀))
    (varAverage_continuous hGc (r n₀) (r n-r n₀)) (ε/3)
    (varAverage_perturb hFG hF hGc _ _) j
  rw [← hn] at h₂
  rw [dist_zero_right]
  let f := unitCoeff (varTrace F (r n)) j
  let g := unitCoeff (varTrace G (r n)) j
  let a := unitCoeff (varAverage F (r n₀) (r n-r n₀)) j
  change ‖f-a‖ < ε
  calc
    _ = ‖(f-g)-(a-g)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖f-g‖ + ‖a-g‖ := norm_sub_le _ _
    _ < ε := by linarith

end KAM.Supplement
