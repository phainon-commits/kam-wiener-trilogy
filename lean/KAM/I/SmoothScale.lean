import KAM.I.ShellSmooth
import KAM.I.SmoothArithmetic

/-! Scale the load once in the cubic Wiener norm. The parameter used for
the shell construction is independent of all higher derivative bounds. -/
noncomputable section
namespace KAM.I.Smooth
open Strip Shell
open scoped ContDiff ComplexConjugate

theorem scaled_moment {a : Strip.Seq} {r : ℝ} (h : Wiener.Mem (Wiener.weight r) a) (w : ℂ) :
    Wiener.Mem (Wiener.weight r) (w • a) ∧
    Wiener.size (Wiener.weight r) (w • a) = ‖w‖ * Wiener.size (Wiener.weight r) a := by
  have hh (k : ℤ) : Wiener.weight r k * ‖(w • a) k‖ = ‖w‖ * (Wiener.weight r k * ‖a k‖) := by
    rw [Pi.smul_apply,smul_eq_mul,norm_mul,mul_left_comm]
  unfold Wiener.Mem Wiener.size
  simp_rw [hh,tsum_mul_left]
  exact ⟨Summable.mul_left _ h,True.intro⟩

theorem normalize {a : Strip.Seq} (ha : RealSeq a) (hz : a 0 = 0) (hm : Moments a) :
    ∃ B : ℝ, 0 < B ∧ ∃ b, Data 3 b ∧ Moments b ∧ (B:ℂ) • b = a := by
  let B := Wiener.size (Wiener.weight 3) a + 1
  have h₀ : 0 ≤ Wiener.size (Wiener.weight 3) a :=
    tsum_nonneg fun k => mul_nonneg (Wiener.weight_pos _ k).le (norm_nonneg _)
  have hB : 0 < B := add_pos_of_nonneg_of_pos h₀ one_pos
  have hB' : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  let w := (B:ℂ)⁻¹
  have h₃ : Wiener.Mem (Wiener.weight 3) a := by simpa using hm 3
  obtain ⟨h₁,h₂⟩ := scaled_moment h₃ w
  refine ⟨B,hB,w • a,⟨?_,?_,h₁,?_⟩,fun n => (scaled_moment (hm n) w).1,?_⟩
  · intro k
    simp [w,ha k]
  · simp [hz]
  · rw [h₂, show ‖w‖ = B⁻¹ by simp [w,Complex.norm_real,abs_of_pos hB],
      inv_mul_le_iff₀ hB,mul_one]
    exact le_add_of_nonneg_right zero_le_one
  · rw [smul_smul,show (B:ℂ) * w = 1 from mul_inv_cancel₀ hB',one_smul]

theorem smooth_branch {α : ℝ} (hα : Diophantine α) {a : Strip.Seq}
    (ha : RealSeq a) (hz : a 0 = 0) (hm : Moments a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, |c| < δ →
      ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ StrictMono q ∧
        LiftSolution α (realForce ((c:ℂ) • a)) q := by
  obtain ⟨hw,γ,hγ,hd⟩ := hα.strip
  obtain ⟨C,h,hd₀,hs⟩ := real_branch hw hd hγ (show 2*(1:ℝ)+1 ≤ 3 by norm_num)
  obtain ⟨B,hB,b,d,hb,he⟩ := normalize ha hz hm
  refine ⟨small 1 C 3 / B,div_pos hd₀ hB,fun c hc => ?_⟩
  have hx : |c*B| ≤ small 1 C 3 := by
    rw [abs_mul,abs_of_pos hB]
    exact ((lt_div_iff₀ hB).mp hc).le
  obtain ⟨v,_,_,hmono,_,hq,_,hv,_⟩ := hs b d (c*B) hx
  have hp : RealParameter 1 C 3 ((c*B:ℝ):ℂ) := ⟨rfl,by simpa using hx⟩
  rw [Complex.ofReal_mul,← smul_smul,he] at hq
  exact ⟨realLift v,h.smooth_lift d hp hv hb,hmono,hq⟩

end KAM.I.Smooth
