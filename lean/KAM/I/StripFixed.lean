import KAM.I.StripLipschitz
import KAM.I.Wiener
import Mathlib.Topology.MetricSpace.Contracting

/-! Fixed points in the analytic Wiener norm, using the complete weighted
coordinate space rather than pointwise convergence of formal series. -/
noncomputable section
namespace KAM.I.Strip
open scoped NNReal

theorem fixed_point {ρ R : ℝ} (hR : 0 ≤ R) (T : Seq → Seq)
    (hm : ∀ f, Mem ρ f → size ρ f ≤ R → Mem ρ (T f) ∧ size ρ (T f) ≤ R)
    (hl : ∀ f g, Mem ρ f → Mem ρ g → size ρ f ≤ R → size ρ g ≤ R →
      size ρ (T f - T g) ≤ (1/2) * size ρ (f-g)) :
    ∃ f, Mem ρ f ∧ size ρ f ≤ R ∧ T f = f := by
  let S := Metric.closedBall (0 : Wiener.L1) R
  have : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self hR⟩⟩
  let F := fun a : S => Wiener.coeff (weight ρ) a.val
  have hf (a : S) : Mem ρ (F a) := Wiener.mem_coeff (weight_pos ρ) a.val
  have ha (a : S) : size ρ (F a) ≤ R := by
    have he : size ρ (F a) = ‖a.val‖ := Wiener.size_coeff (weight_pos ρ) _
    rw [he]
    rw [← dist_zero_right a.val]
    exact Metric.mem_closedBall.mp a.property
  have ht (a : S) := hm _ (hf a) (ha a)
  let G := fun a : S => Wiener.pack (weight_pos ρ) (f := T (F a)) (ht a).1
  have hg (a : S) : G a ∈ S := by
    have he : ‖G a‖ = size ρ (T (F a)) :=
      Wiener.norm_pack (weight_pos ρ) (f := T (F a)) (ht a).1
    rw [Metric.mem_closedBall, dist_zero_right, he]
    exact (ht a).2
  let A : S → S := fun x => ⟨G x, hg x⟩
  have he (a : S) : F (A a) = T (F a) :=
    Wiener.coeff_pack (weight_pos ρ) (f := T (F a)) (ht a).1
  have hd (x y : S) : dist x y = size ρ (F x - F y) := by
    change dist x.val y.val = _
    rw [dist_eq_norm]
    exact Wiener.norm_sub (weight_pos ρ) x.val y.val
  have hc : ContractingWith (⟨(1/2:ℝ), by norm_num⟩ : ℝ≥0) A := by
    refine ⟨by change (1/2:ℝ) < 1; norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    rw [hd, he, he, hd]
    exact hl _ _ (hf x) (hf y) (ha x) (ha y)
  let a := hc.fixedPoint A
  have hfix : A a = a := hc.fixedPoint_isFixedPt
  exact ⟨F a, hf a, ha a, (he a).symm.trans (congrArg F hfix)⟩

variable {ρ R : ℝ} {w u : Seq}

theorem compose_on_ball (hp : 0 ≤ ρ) (hw : Mem (ρ+R) w)
    (hu : Mem ρ u) (hb : size ρ u ≤ R) :
    Mem ρ (compose w u) ∧ size ρ (compose w u) ≤ size (ρ+R) w := by
  have ht := hw.restrict (add_le_add_right hb ρ)
  have hx := compose_bound hu hp ht.1
  exact ⟨hx.1, hx.2.trans ht.2⟩

theorem inverse_strip (hp : 0 ≤ ρ) (hw : Mem (ρ+R) w)
    (hw' : Mem (ρ+R) (Coeff.diagonal mode w)) (hb : size (ρ+R) w ≤ R)
    (hd : size (ρ+R) (Coeff.diagonal mode w) ≤ 1/2) :
    ∃ v, Mem ρ v ∧ size ρ v ≤ size (ρ+R) w ∧ compose w v = v ∧
      ∀ z : ℂ, |z.im| ≤ ρ → |(z + eval v z).im| ≤ ρ+R ∧
        z + eval v z - eval w (z + eval v z) = z := by
  have hR := (size_nonneg _ _).trans hb
  have hm (f) (hf : Mem ρ f) (h : size ρ f ≤ R) :
      Mem ρ (compose w f) ∧ size ρ (compose w f) ≤ R := by
    have ht := compose_on_ball hp hw hf h
    exact ⟨ht.1, ht.2.trans hb⟩
  obtain ⟨v, hv, hvR, he⟩ := fixed_point hR (compose w) hm
    (fun f g hf hg h₁ h₂ => (compose_diff hf hg hp h₁ h₂ hw hw').trans
      (mul_le_mul_of_nonneg_right hd (size_nonneg _ _)))
  have ht := (compose_on_ball hp hw hv hvR).2
  rw [he] at ht
  refine ⟨v, hv, ht, he, ?_⟩
  intro z hz
  constructor
  · rw [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add hz
      ((Complex.abs_im_le_norm _).trans ((hv.eval_bound hz).trans hvR)))
  · have eq := eval_compose hv (hw.restrict (add_le_add_right hvR ρ)).1 hz
    rw [he] at eq
    rw [← eq, add_sub_cancel_right]

end KAM.I.Strip
