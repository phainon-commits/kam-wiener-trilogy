import KAM.II.EffectiveCorrect

/-! Only the final correction is projected. The loss of width on retained
frequencies costs a constant, and the true high-frequency tail is exponentially small. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip
open Wiener (indices)
variable {ρ R V : ℝ} {v u : Strip.Seq} {K : ℕ}

def project (K : ℕ) (f : Strip.Seq) (i : ℤ) :=
  if i ≠ 0 ∧ i.natAbs ≤ K then f i else 0

theorem project_support (K : ℕ) (f : Strip.Seq) :
    Jet.Supported (indices K) (project K f) := by
  intro i hi
  rw [Wiener.mem_indices] at hi
  simp [project,hi]

@[simp] theorem project_zero (K : ℕ) (f : Strip.Seq) : project K f 0 = 0 := by
  simp [project]

theorem project_id (h : Jet.Supported (indices K) v) (hz : v 0 = 0) : project K v = v := by
  funext i
  by_cases hi : i = 0
  · simp [hi,hz]
  by_cases h' : i.natAbs ≤ K
  · simp [project,hi,h']
  simp [project,h',h i (by simpa using h')]

theorem project_sub (K : ℕ) (u v : Strip.Seq) :
    project K (u-v) = project K u - project K v := by
  funext i
  simp only [project,Pi.sub_apply]
  split <;> simp

theorem project_bound (hv : Mem 0 v) (hρ : 0 ≤ ρ) (hk : ρ*K ≤ 1) :
    size ρ (project K v) ≤ Real.exp (2*Real.pi) * size 0 v := by
  have hm (k) : mass ρ (project K v) k ≤ Real.exp (2*Real.pi) * mass 0 v k := by
    rw [mass,mass,project,weight_real,one_mul]
    split
    · rename_i hi
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have h₁ : |(k:ℝ)| ≤ K := by
        rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
        exact Nat.cast_le.mpr hi.2
      unfold weight
      rw [mul_assoc]
      exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity)
        ((mul_le_mul_of_nonneg_left h₁ hρ).trans hk))
    · rw [norm_zero,mul_zero];positivity
  exact (((project_support K v).mem ρ).summable.tsum_le_tsum hm
    (hv.summable.mul_left _)).trans_eq tsum_mul_left

theorem project_tail (hu : Mem R u) (hz : u 0 = 0) (hR : ρ ≤ R)
    (hk : V ≤ (R-ρ)*K) :
    size ρ (u-project K u) ≤ Real.exp (-V) * size R u := by
  have hm (k) : mass ρ (u-project K u) k ≤ Real.exp (-V) * mass R u k := by
    rw [mass,mass,Pi.sub_apply,project]
    split
    · rw [sub_self,norm_zero,mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (mass_nonneg _ _ _)
    rename_i hi
    by_cases he : k = 0
    · simp [he,hz]
    have h₁ : (K:ℝ) ≤ |(k:ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact Nat.cast_le.mpr (by omega)
    rw [sub_zero,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold weight
    rw [← Real.exp_add,Real.exp_le_exp]
    have ht := (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hR))
    have h₂ := mul_le_mul_of_nonneg_right
      (show 1 ≤ 2*Real.pi by linarith [Real.two_le_pi])
      (mul_nonneg (sub_nonneg.mpr hR) (abs_nonneg (k:ℝ)))
    linarith
  exact ((((hu.restrict hR).1.sub ((project_support K u).mem ρ)).1.summable.tsum_le_tsum
    hm (hu.summable.mul_left _))).trans_eq tsum_mul_left

theorem restart_bound (hu : Mem R u) (hz : u 0 = 0) (hb : size R u ≤ 1)
    (hρ : 0 ≤ ρ) (hR : ρ ≤ R) (hk : ρ*K ≤ 1) (ht : V ≤ (R-ρ)*K)
    (hv : Mem 0 (v-u)) :
    size ρ (u-project K v) ≤ Real.exp (-V) + Real.exp (2*Real.pi) * size 0 (v-u) := by
  have he := project_bound hv hρ hk
  have hd := project_tail hu hz hR ht
  have ha := (((hu.restrict hR).1.sub ((project_support K u).mem ρ)).1.sub
    ((project_support K (v-u)).mem ρ)).2
  rw [project_sub,sub_sub_sub_cancel_right] at ha
  rw [project_sub] at he
  exact ha.trans (add_le_add (hd.trans (mul_le_of_le_one_right (by positivity) hb)) he)

end KAM.II.Effective
