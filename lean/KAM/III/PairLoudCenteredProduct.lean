import KAM.III.PairLoudSecondTaylor
import KAM.III.PairLoudVectorPower

noncomputable section
namespace KAM.III.History.Loud
open Filter

theorem ProfilePower.scalar_second_term {ι : Type*} {l : Filter ι} {U s : ι → ℝ}
    {f : ι → ℝ → ℝ} {a b : ℝ} (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (hs : ScalarPower l U s b) (hb : b < 0) :
    ProfilePower l U (fun i x => f i (x+s i)+f i (x-s i)-2*f i x-(s i)^2*deriv (deriv (f i)) x) (a+3*b) := by
  intro n
  obtain ⟨C,hC,h⟩ := hf (n+3)
  obtain ⟨K,hK,hSh⟩ := hs
  refine ⟨2*binomBudget n*shiftCost n 1*C*K^3,by positivity [binomBudget_nonneg n,shiftCost_nonneg n zero_le_one],?_⟩
  filter_upwards [h,hSh,pow_eventual_le_one hU (B:=K) hb,hU.eventually (eventually_gt_atTop (0:ℝ))] with i hi hsi h₁ hp
  apply (hi.second_order_term (hsi.trans h₁)).mono
  rw [Real.rpow_add hp,show (3:ℝ)*b=b*3 by ring,Real.rpow_mul hp.le, show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hsi 3)
    (by positivity [binomBudget_nonneg n,shiftCost_nonneg n zero_le_one,hi.nonneg])).trans_eq (by ring)

theorem ProfilePower.scalar_step {ι : Type*} {l : Filter ι} {U s : ι → ℝ}
    {f : ι → ℝ → ℝ} {a b : ℝ} (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (hs : ScalarPower l U s b) (hb : b < 0) :
    ProfilePower l U (fun i x => f i (x+s i)-f i x) (a+b) := by
  exact hf.fixed_step hU (by simpa only [Real.norm_eq_abs] using hs.abs) hb

theorem ProfilePower.scalar_even {ι : Type*} {l : Filter ι} {U s : ι → ℝ}
    {f : ι → ℝ → ℝ} {a b : ℝ} (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (hs : ScalarPower l U s b) (hb : b < 0) :
    ProfilePower l U (fun i x => f i (x+s i)+f i (x-s i)-2*f i x) (a+2*b) := by
  have H := hf.fixed_even hU (v:=s) (by simpa only [Real.norm_eq_abs] using hs.abs) hb
  unfold profileSecond at H
  convert H using 1
  funext i x
  simp only [sub_eq_add_neg,nsmul_eq_mul,Nat.cast_ofNat]

theorem ProfilePower.scalar_odd {ι : Type*} {l : Filter ι} {U s : ι → ℝ}
    {f : ι → ℝ → ℝ} {a b : ℝ} (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (hs : ScalarPower l U s b) (hb : b < 0) :
    ProfilePower l U (fun i x => f i (x+s i)-f i (x-s i)-2*s i*deriv (f i) x) (a+2*b) := by
  have H := hf.fixed_odd hU (v:=s) (by simpa only [Real.norm_eq_abs] using hs.abs) hb
  convert H using 1
  funext i x
  rw [fderiv_real_direction]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem ScalarPower.neg {ι : Type*} {l : Filter ι} {U f : ι → ℝ} {a : ℝ}
    (hf : ScalarPower l U f a) : ScalarPower l U (fun i => -f i) a := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,h.mono fun _ hi => by simpa only [abs_neg] using hi⟩

theorem ProfilePower.centered_product {ι : Type*} {l : Filter ι} {U s t : ι → ℝ}
    {f g : ι → ℝ → ℝ} {a b c d e : ℝ} {n : ℕ} (j k : Fin n)
    (hU : Tendsto U l atTop) (hf : ProfilePower l U f a) (hg : ProfilePower l U g b)
    (hs : ScalarPower l U s c) (ht : ScalarPower l U t d) (hc : c < 0) (hd : d < 0)
    (he : max (3*c) (max (2*d) (c+d)) ≤ e) :
    ProfilePower l U (fun i (x : Fin n → ℝ) =>
      f i (x j+s i)*g i (x k+t i)+f i (x j-s i)*g i (x k-t i)-2*f i (x j)*g i (x k)-
        (s i)^2*deriv (deriv (f i)) (x j)*g i (x k)) (a+b+e) := by
  have hU' := hU.eventually (eventually_gt_atTop (0:ℝ))
  have hU₁ := hU.eventually (eventually_ge_atTop (1:ℝ))
  have hE₁ := (le_max_left _ _).trans he
  have hE₂ := (le_max_left _ _).trans ((le_max_right _ _).trans he)
  have hE₃ := (le_max_right _ _).trans ((le_max_right _ _).trans he)
  have h₁ := (((hf.scalar_second_term hU hs hc).coord j).smul hU' (hg.coord k)).weaken hU₁
    (show a+3*c+b ≤ a+b+e by linarith only [hE₁])
  have h₂ := ((hf.coord j).smul hU' ((hg.scalar_even hU ht hd).coord k)).weaken hU₁
    (show a+(b+2*d) ≤ a+b+e by linarith only [hE₂])
  have hStep (s' t' : ι → ℝ) (hS : ScalarPower l U s' c) (hT : ScalarPower l U t' d) :=
    (((hf.scalar_step hU hS hc).coord j).smul hU' ((hg.scalar_step hU hT hd).coord k)).weaken hU₁
      (show a+c+(b+d) ≤ a+b+e by linarith only [hE₃])
  have h₃ := hStep s t hs ht
  have h₄ := hStep _ _ hs.neg ht.neg
  have H := ((h₁.add h₂).add h₃).add h₄
  convert H using 1
  funext i x
  simp only [smul_eq_mul,Pi.add_apply,sub_eq_add_neg]
  ring

end KAM.III.History.Loud
