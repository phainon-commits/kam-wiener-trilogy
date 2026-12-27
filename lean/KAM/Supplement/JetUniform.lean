import KAM.Supplement.JetBootstrap

/-! Uniform analytic control at the inner width. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X)

theorem jet_uniform {ω γ C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 γ C r) :
    ∃ K J : ℝ, 0 < K ∧ 0 < J ∧ ∀ (G : X) (N : ℕ) (t : ℝ),
      ‖G‖ ≤ t → t ≤ Shell.small 2 C r → J*t ≤ 1/2 → (J*t)^2200*(N:ℝ)^4 ≤ 1 →
        jetGood N (jetU ω G) (1/128) (K*jetA ω G N) ∧
          jetGood N (jetV ω G) (1/128) (K*jetC ω G N) := by
  let w : ℝ := jetWidth/(2*2200)
  let d : ℝ := w/4
  have hw₀ : 0 < w := by norm_num [w,jetWidth]
  have hd : 0 < d := by positivity
  obtain ⟨K₀,hK₀,hSeed⟩ := jet_seed sp reg
  obtain ⟨K₁,hK₁,hGlob⟩ := jet_global_single sp hd
  let c₁ := Real.exp (4*Real.pi)*(4960/d+120)*K₁^2
  let c₂ := jetEdgeConstant d K₁ γ
  let J := max c₁ c₂
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hJ : 0 < J := hc₁.trans_le (le_max_left _ _)
  refine ⟨2*jetLinearConstant+K₀,J,add_pos (mul_pos (by norm_num) jetLinearConstant_pos) hK₀,hJ,?_⟩
  intro G N t hG ht hb he
  have ht₀ : 0 ≤ t := (norm_nonneg _).trans hG
  let A := jetA ω G N
  let B := jetC ω G N
  have hA : 0 ≤ A := jetA_nonneg _ _ _
  have hB : 0 ≤ B := jetC_nonneg _ _ _
  let Pred c x := 0 ≤ x ∧ jetGood N (jetU ω G) c (x*A) ∧ jetGood N (jetV ω G) c (x*B)
  have hmono {c x y : ℝ} (hle : x ≤ y) (h : Pred c x) : Pred c y :=
    ⟨h.1.trans hle,jetGood_mono (mul_le_mul_of_nonneg_right hle hA) h.2.1,
      jetGood_mono (mul_le_mul_of_nonneg_right hle hB) h.2.2⟩
  have hstart : Pred jetWidth (K₀*(N:ℝ)^4) := by
    exact ⟨by positivity,hSeed G N (hG.trans ht)⟩
  have hstep (i : ℕ) (hi : i < 2200) (x : ℝ) (hx : Pred (jetWidth-(i:ℝ)*w) x) :
      Pred (jetWidth-((i+1:ℕ):ℝ)*w) (jetLinearConstant+J*t*x) := by
    have hβ : 0 ≤ jetWidth-((i+1:ℕ):ℝ)*w := by
      have hI : ((i+1:ℕ):ℝ) ≤ 2200 := by exact_mod_cast Nat.succ_le_of_lt hi
      dsimp [w]
      norm_num [jetWidth] at *
      linarith
    have hα : jetWidth-(i:ℝ)*w ≤ jetWidth := sub_le_self _ (by positivity)
    have hgap : ((jetWidth-(i:ℝ)*w)-(jetWidth-((i+1:ℕ):ℝ)*w))/4 = d := by
      push_cast
      dsimp [d]
      ring
    have h := jet_boot_step reg hw hG ht hd hgap hβ hα hK₁.le hGlob hx.2.1 hx.2.2
      (mul_nonneg hx.1 hA) (mul_nonneg hx.1 hB)
    have hb₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show c₁ ≤ J from le_max_left _ _) ht₀) hx.1
    have hb₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show c₂ ≤ J from le_max_right _ _) ht₀) hx.1
    refine ⟨add_nonneg jetLinearConstant_pos.le (mul_nonneg (mul_nonneg hJ.le ht₀) hx.1),
      jetGood_mono ?_ h.1,jetGood_mono ?_ h.2⟩
    · have hh := mul_le_mul_of_nonneg_right hb₁ hA
      change jetLinearConstant*A + c₁*t*(x*A) ≤ (jetLinearConstant+J*t*x)*A
      nlinarith only [hh]
    · have hh := mul_le_mul_of_nonneg_right hb₂ hB
      change jetLinearConstant*B + c₂*t*(x*B) ≤ (jetLinearConstant+J*t*x)*B
      nlinarith only [hh]
  have h := jet_recurrence Pred (N := 2200) (b := J*t) jetLinearConstant_pos.le hb
    (fun _ _ _ => hmono) hstart hstep
  have hInner : jetWidth-((2200:ℕ):ℝ)*w = 1/128 := by norm_num [w,jetWidth]
  rw [hInner] at h
  have hrem := mul_le_mul_of_nonneg_left he hK₀.le
  have hbound : 2*jetLinearConstant+(J*t)^2200*(K₀*(N:ℝ)^4) ≤ 2*jetLinearConstant+K₀ := by
    calc
      _ = 2*jetLinearConstant+K₀*((J*t)^2200*(N:ℝ)^4) := by ring
      _ ≤ _ := by linarith only [hrem]
  exact (hmono hbound h).2

end KAM.Supplement
