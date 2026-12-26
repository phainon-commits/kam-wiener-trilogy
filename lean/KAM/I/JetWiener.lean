import KAM.I.Wiener
import KAM.I.StripLoss
import KAM.I.JetFourier
import KAM.I.DiffSeries

/-! Passing analytic remainders to the actual weighted real Wiener spaces. -/
noncomputable section
namespace KAM.I.Jet
open Strip Wiener

def unpack (r : ℝ) : X →ₗ[ℝ] Seq where
  toFun x := coeff (Wiener.weight r) x
  map_add' x y := by
    funext k
    change (x.val+y.val) k / _ = _ + _
    simp [coeff,add_div]
  map_smul' z x := by
    funext k
    change (z • x.val) k / _ = z • (_ / _)
    simp [lp.coeFn_smul,Complex.real_smul,mul_div_assoc]

theorem unpack_inj (r : ℝ) : Function.Injective (unpack r) :=
  fun _ _ h => Subtype.ext (coeff_ext (Wiener.weight_pos r) h)

theorem unpack_norm (r : ℝ) (x : X) :
    ‖x‖ = Wiener.size (Wiener.weight r) (unpack r x) :=
  (size_coeff (Wiener.weight_pos r) x.val).symm

theorem unpack_real (r : ℝ) (x : X) : unpack r x 0 = 0 ∧ RealSeq (unpack r x) :=
  coeff_real r x

theorem unpack_row (r : ℝ) (n : ℕ) (a : ℕ → X) (z : ℝ) :
    unpack r (Grid.row n a z) =
      ∑ j ∈ Finset.range n, (z:ℂ)^j • unpack r (a j) := by
  rw [Grid.row,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  funext k
  simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_pow,smul_eq_mul]

def loss (r : ℝ) := 1 + rate r 1

theorem loss_pos {r : ℝ} (hr : 0 ≤ r) : 0 < loss r := by unfold loss rate; positivity

theorem weight_loss {r : ℝ} (hr : 0 ≤ r) (k : ℤ) :
    Wiener.weight r k ≤ loss r * Strip.weight 1 k := by
  rcases eq_or_ne k 0 with rfl|hk
  · have h : 0 ≤ rate r 1 := by unfold rate; positivity
    simpa [Wiener.weight,loss] using h
  · have h : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
    rw [Wiener.weight,max_eq_right h]
    exact (power_loss hr one_pos k).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Strip.weight_pos _ _).le)

theorem analytic_weight {r : ℝ} (hr : 0 ≤ r) {f : Seq} (hf : Strip.Mem 1 f) :
    Wiener.Mem (Wiener.weight r) f ∧
    Wiener.size (Wiener.weight r) f ≤ loss r*Strip.size 1 f := by
  have h (k : ℤ) : Wiener.weight r k * ‖f k‖ ≤ loss r*mass 1 f k := by
    rw [mass,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_loss hr _) (norm_nonneg _)
  have hs := hf.summable.mul_left (loss r)
  have hm := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Wiener.weight_pos _ _).le (norm_nonneg (f k))) h hs
  exact ⟨hm,(hm.tsum_le_tsum h hs).trans_eq tsum_mul_left⟩

theorem pack_real {r : ℝ} (hr : 0 ≤ r) {f : Seq} (hf : Strip.Mem 1 f)
    (hrf : RealSeq f) (hz : f 0 = 0) : ∃ x : X, unpack r x = f := by
  let x := pack (Wiener.weight_pos r) (analytic_weight hr hf).1
  have hm : x ∈ X := by
    change x 0 = 0 ∧ ∀ k, x (-k) = star (x k)
    constructor
    · change ((Wiener.weight r 0 : ℂ)*f 0) = 0
      rw [hz,mul_zero]
    · intro k
      change ((Wiener.weight r (-k) : ℂ)*f (-k)) = star ((Wiener.weight r k : ℂ)*f k)
      simp [Wiener.weight_neg,hrf k]
  exact ⟨⟨x,hm⟩,coeff_pack (Wiener.weight_pos r) (analytic_weight hr hf).1⟩

end KAM.I.Jet
