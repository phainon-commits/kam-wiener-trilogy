import KAM.III.CellFolding
import KAM.III.ProfileBudget

/-! Folding bounded fields onto the actual Q + ℓP progression. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Cells Profile MeasureTheory

def foldDown (P : ℕ) (g : ℝ → ℂ) (y : ℝ) := (P:ℂ)⁻¹ * pack P g (y/P)

theorem fold_bound {g : ℝ → ℂ} (hp : 0 < P) (hg : ∀ x, ‖g x‖ ≤ 1) (y : ℝ) :
    ‖foldDown P g y‖ ≤ 1 := by
  rw [foldDown,norm_mul,norm_inv,Complex.norm_natCast,← div_eq_inv_mul,
    div_le_iff₀ (by positivity),one_mul]
  unfold pack
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hg (y/(P:ℝ)+node P i))).trans_eq
    (by simp))

theorem fold_coeff {g : ℝ → ℂ} (hp : 0 < P) (hg : Cells.Field g) (k : ℤ) :
    unitCoeff (foldDown P g) k = unitCoeff g ((P:ℤ)*k) := by
  let f (x : ℝ) := pack P g x*wave (-((P:ℤ)*k)) x
  have hz (x : ℝ) : wave (-((P:ℤ)*k)) (↑(x/(P:ℝ)):ℂ) = wave (-k) x := by
    unfold wave mode
    congr 1
    push_cast
    have hc : (P:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  change _ = moment g ((P:ℤ)*k)
  rw [moment_fold hp hg (dvd_mul_right _ _)]
  have he : (∫ x in (0:ℝ)..step P, f x) = ∫ y in (0:ℝ)..1, (P:ℂ)⁻¹ * f (y/P) := by
    rw [intervalIntegral.integral_const_mul]
    simpa only [zero_div,one_div,step,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast] using
      (intervalIntegral.inv_smul_integral_comp_div (a := (0:ℝ)) (b := (1:ℝ)) f (P:ℝ)).symm
  rw [he]
  simp only [unitCoeff,foldDown,f,hz,mul_assoc]

theorem cluster_fold {g : ℝ → ℂ} (hp : 0 < P) (h : Measurable g) (hg : ∀ x, ‖g x‖ ≤ 1)
    (Q : ℕ) :
    ∃ G : ℝ → ℂ, Measurable G ∧ (∀ y, ‖G y‖ ≤ 1) ∧
      ∀ k : ℤ, unitCoeff G k = unitCoeff g ((Q:ℤ)+k*(P:ℤ)) := by
  let d := fun x : ℝ => g x*wave (-(Q:ℤ)) x
  have hd : ∀ x, ‖d x‖ ≤ 1 := fun x => by simpa [d,wave_real] using hg x
  have hf : Cells.Field d := ⟨h.mul (wave_continuous _).measurable,1,hd⟩
  refine ⟨foldDown P d,measurable_const.mul
    ((hf.fold P).meas.comp (measurable_id.div_const _)),fold_bound hp hd,?_⟩
  intro k
  rw [fold_coeff hp hf]
  simp only [unitCoeff,d,show -((Q:ℤ)+k*(P:ℤ)) = -(Q:ℤ) + -((P:ℤ)*k) by ring,
    wave_add,mul_assoc]

end KAM.III.Sharp
