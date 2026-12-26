import KAM.III.PairQuietControl

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Moment KAM.III.Lattice

variable {ω ρ : ℝ} {hw : Irrational ω} {d : ℕ} {f : Seq}

theorem QuietLink.unique {hw : Irrational ω} {C t : ℝ} (reg : Shell.Regime ω 2 1 C r)
    {K L : ℕ} {f : Wiener.X} {ξ ζ : Seq} (hK : 0 < K) (hKL : K ≤ L)
    (hf : ‖f‖ ≤ Shell.small 2 C r)
    (x : QuietLink ω t K L f ξ) (y : QuietLink ω t K L f ζ) : ξ=ζ := by
  have hρ := Relative.width_pos (hK.trans_le hKL)
  have hq := Relative.width_spare hK hKL
  have hu := Relative.prefix_solution reg hw hf hK
  have hfd := hu.deriv.restrict hq
  have h := x.good.eqn.dist y.good.eqn hρ.le (hu.mem.restrict hq).1 hfd.1
    (hfd.2.trans (hu.small.trans (by norm_num))) x.good.mem y.good.mem x.good.bound y.good.bound
  exact sub_eq_zero.mp ((x.good.mem.sub y.good.mem).1.size_eq_zero (by simpa only [sub_self,size_zero,mul_zero] using h))

theorem jet_drop (U d : ℕ) (f : Seq) : Slow.jet d (Lattice.drop U f)=Lattice.drop U (Slow.jet d f) := by
  funext i
  unfold Lattice.drop
  by_cases hi : i ∈ Lattice.off U
  · rw [jet_apply,Set.indicator_of_mem hi,Set.indicator_of_mem hi,jet_apply]
  · rw [jet_apply,Set.indicator_of_notMem hi,Set.indicator_of_notMem hi,mul_zero]

theorem control_of_jets {U : ℝ} (hU : 0 < U) {A B : ℝ}
    (hf : Mem ρ f) (hA : size ρ f ≤ A) (hd : Mem ρ (Slow.jet d f)) (hB : size ρ (Slow.jet d f) ≤ B) :
    Control d U ρ f (2^d*(A+(2*Real.pi*U)⁻¹^d*B)) := by
  let c := (2*Real.pi*U)⁻¹^d
  have hc : 0 ≤ c := by unfold c; positivity
  have hh := (hf.summable.add (hd.summable.mul_left c)).mul_left (2^d:ℝ)
  refine Bound.by_majorant (scaled_pos hU) hh ?_ ?_
  · intro i
    have hi : Moment.step U i ≤ 2*max 1 (|(i:ℝ)|/U) := by
      unfold Moment.step
      linarith only [le_max_left (1:ℝ) (|(i:ℝ)|/U),le_max_right (1:ℝ) (|(i:ℝ)|/U)]
    have hb := pow_le_pow_left₀ (step_pos hU i).le hi d
    have hi' : ((max 1 (|(i:ℝ)|/U))^d:ℝ) ≤ 1+(|(i:ℝ)|/U)^d := by
      rcases le_total (1:ℝ) (|(i:ℝ)|/U) with h|h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
      · rw [max_eq_left h,one_pow]; exact le_add_of_nonneg_right (by positivity)
    have hf' : c * mass ρ (Slow.jet d f) i =
        (|(i:ℝ)|/U)^d*mass ρ f i := by
      unfold c
      rw [mass,jet_apply,norm_mul,norm_pow,norm_mode,mass]
      have he : ((2*Real.pi*U)⁻¹)^d*(2*Real.pi*|(i:ℝ)|)^d = (|(i:ℝ)|/U)^d := by
        rw [← mul_pow]
        congr 1
        have hπ := Real.pi_pos
        field_simp
      rw [← he]
      ring
    rw [mul_pow] at hb
    have h := hb.trans (mul_le_mul_of_nonneg_left hi' (by positivity : (0:ℝ)≤2^d))
    change scaled d U ρ i * ‖f i‖ ≤ (2^d:ℝ)*(mass ρ f i+c*mass ρ (Slow.jet d f) i)
    calc
      _ = (Moment.step U i)^d * mass ρ f i := by unfold scaled mass; ring
      _ ≤ (2^d*(1+(|(i:ℝ)|/U)^d))*mass ρ f i := mul_le_mul_of_nonneg_right h (mass_nonneg _ _ _)
      _ = _ := by rw [hf']; ring
  · change (∑' i : ℤ, (2^d:ℝ)*(mass ρ f i+c*mass ρ (Slow.jet d f) i)) ≤ _
    rw [tsum_mul_left,hf.summable.tsum_add (hd.summable.mul_left c),tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (add_le_add hA (mul_le_mul_of_nonneg_left hB hc)) (by positivity)

end KAM.III.History
