import KAM.I.ShellStep

/-! Exact positive accounting for Fourier prefixes, including the first shell. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton

def level (n : ℕ) := (2:ℝ)^n
def cut (n : ℕ) (f : Strip.Seq) (i : ℤ) : ℂ :=
  if |(i:ℝ)| ≤ level n / 2 then f i else 0
def band (n : ℕ) (f : Strip.Seq) := cut (n+1) f - cut n f
def spent (r : ℝ) (n : ℕ) (f : Strip.Seq) := Wiener.size (Wiener.weight r) (cut n f)
def charge (r : ℝ) (n : ℕ) (f : Strip.Seq) := Wiener.size (Wiener.weight r) (band n f)

structure Data (r : ℝ) (f : Strip.Seq) : Prop where
  real : RealSeq f
  mean : f 0 = 0
  mem : Wiener.Mem (Wiener.weight r) f
  size_le : Wiener.size (Wiener.weight r) f ≤ 1

variable {r : ℝ} {f : Strip.Seq}

theorem from_unit (r : ℝ) (x : Wiener.X) (hx : ‖x‖ ≤ 1) :
    Data r (Wiener.coeff (Wiener.weight r) x) :=
  ⟨(Wiener.coeff_real r x).2,(Wiener.coeff_real r x).1,
    Wiener.mem_coeff (Wiener.weight_pos r) x,
    (Wiener.size_coeff (Wiener.weight_pos r) x).trans_le hx⟩

theorem level_ge (n : ℕ) : 1 ≤ level n := one_le_pow₀ (by norm_num)
theorem level_pos (n : ℕ) : 0 < level n := zero_lt_one.trans_le (level_ge n)
@[simp] theorem level_succ (n : ℕ) : level (n+1)/2 = level n := by
  rw [level,pow_succ,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]; rfl

theorem Data.cut_zero (h : Data r f) : cut 0 f = 0 := by
  funext i
  by_cases hi : i = 0
  · simp [cut,hi,h.mean]
  · have hn : (1:ℝ) ≤ |(i:ℝ)| := by
      exact_mod_cast (show 1 ≤ |i| from Int.add_one_le_of_lt (abs_pos.mpr hi))
    have he : ¬ |(i:ℝ)| ≤ level 0 / 2 := by simp [level]; linarith
    simp [cut,he]

theorem Data.cut_force (h : Data r f) (n : ℕ) : Force (cut n f) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (level n / 2)
  apply finite_force (s := Finset.Icc (-(N:ℤ)) (N:ℤ))
  · intro i hi
    have he : ¬ |(i:ℝ)| ≤ level n / 2 := by
      intro hx
      have hh : |i| ≤ (N:ℤ) := by exact_mod_cast (hx.trans hN.le)
      exact hi (Finset.mem_Icc.mpr (abs_le.mp hh))
    simp [cut,he]
  · simp [cut,h.mean]

theorem Data.cut_real (h : Data r f) (n : ℕ) : RealSeq (cut n f) := by
  intro i
  by_cases hi : |(i:ℝ)| ≤ level n / 2 <;> simp [cut,h.real i,hi]

theorem Data.band_real (h : Data r f) (n : ℕ) : RealSeq (band n f) :=
  (h.cut_real _).minus (h.cut_real _)

theorem split_norm (f : Strip.Seq) (n : ℕ) (i : ℤ) :
    ‖cut n f i‖ + ‖band n f i‖ = ‖cut (n+1) f i‖ := by
  by_cases hi : |(i:ℝ)| ≤ level n / 2
  · have hj : |(i:ℝ)| ≤ level n := by linarith [level_pos n]
    simp [cut,band,hi,hj]
  · simp [band,cut,hi]

theorem Data.cut_mem (h : Data r f) (n : ℕ) :
    Wiener.Mem (Wiener.weight r) (cut n f) ∧ spent r n f ≤ 1 := by
  have hs : Summable (fun i => Wiener.weight r i * ‖f i‖) := h.mem
  have he (i) : Wiener.weight r i * ‖cut n f i‖ ≤ Wiener.weight r i * ‖f i‖ := by
    apply mul_le_mul_of_nonneg_left _ (Wiener.weight_pos _ _).le
    unfold cut
    split <;> simp
  have hm := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (Wiener.weight_pos _ i).le (norm_nonneg _)) he hs
  exact ⟨hm,(hm.tsum_le_tsum he hs).trans h.size_le⟩

theorem Data.band_mem (h : Data r f) (n : ℕ) : Wiener.Mem (Wiener.weight r) (band n f) := by
  have he (i) : Wiener.weight r i * ‖band n f i‖ ≤ Wiener.weight r i * ‖cut (n+1) f i‖ := by
    rw [← split_norm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (Wiener.weight_pos _ _).le
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (Wiener.weight_pos _ i).le (norm_nonneg _)) he (h.cut_mem _).1

theorem Data.split (h : Data r f) (n : ℕ) :
    spent r n f + charge r n f = spent r (n+1) f := by
  unfold spent charge Wiener.size
  have hs : Summable (fun i => Wiener.weight r i * ‖cut n f i‖) := (h.cut_mem n).1
  rw [← hs.tsum_add (h.band_mem n)]
  exact tsum_congr fun i => by rw [← mul_add, split_norm]

theorem spent_nonneg (r : ℝ) (n : ℕ) (f : Strip.Seq) : 0 ≤ spent r n f :=
  tsum_nonneg (fun i => mul_nonneg (Wiener.weight_pos _ i).le (norm_nonneg _))
theorem charge_nonneg (r : ℝ) (n : ℕ) (f : Strip.Seq) : 0 ≤ charge r n f :=
  tsum_nonneg (fun i => mul_nonneg (Wiener.weight_pos _ i).le (norm_nonneg _))

theorem Data.band_bound (h : Data r f) (n : ℕ) :
    Band r (level n) (charge r n f) (band n f) := by
  refine ⟨⟨fun ρ => (((h.cut_force _).1 ρ).sub ((h.cut_force _).1 ρ)).1,?_⟩,le_rfl,?_⟩
  · simp [band,cut,h.mean]
  intro i hi
  have hn : ¬ |(i:ℝ)| ≤ level n / 2 := by
    intro hh
    have hj : |(i:ℝ)| ≤ level n := by linarith [level_pos n]
    simp [band,cut,hh,hj] at hi
  refine ⟨(lt_of_not_ge hn).le,?_⟩
  by_contra hh
  simp [band,cut,hn,hh] at hi

theorem Data.total (h : Data r f) :
    Summable (fun i => charge r i f) ∧ (∑' i, charge r i f) ≤ 1 := by
  have he (n) : ∑ i ∈ Finset.range n, charge r i f ≤ 1 := by
    have hh (i) : charge r i f = spent r (i+1) f - spent r i f := by
      linarith [h.split i]
    simp_rw [hh]
    rw [Finset.sum_range_sub (fun i => spent r i f)]
    exact (sub_le_self _ (spent_nonneg _ _ _)).trans (h.cut_mem n).2
  have hs := summable_of_sum_range_le (fun n => charge_nonneg r n f) he
  exact ⟨hs,le_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall he)⟩

end KAM.I.Shell
