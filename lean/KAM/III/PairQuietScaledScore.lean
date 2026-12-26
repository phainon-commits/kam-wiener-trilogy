import KAM.III.PairQuietTruncate
import KAM.III.PairProjection

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II Filter
open Wiener (X proj)

/-- The genuine cutoff score. Only the near part for the already truncated
force enters the hypothesis. The carrier charge absorbs its linear growth. -/
theorem Realization.quiet_certificate_of_scaled_truncated {ω : ℝ} {hw : Irrational ω}
    (h : Realization hw) {C A : ℝ} (reg : Shell.Regime ω 2 1 C r)
    (hA : 0 ≤ A) (hS : 0 < Shell.small 2 C r)
    (hnear : ∀ᶠ j in atTop, (blocks j).loud=false → ∀ L : ℕ,
      (blocks j).k ≤ L → L ≤ (blocks j).Q.curr → (L:ℝ) ≤ lStar (blocks j).P.curr →
      ∀ f : X, proj L f = f → ‖f‖ ≤ (blocks j).t →
      centralMass (blocks j).P.curr L
        (carrier (L:ℤ) (axis ω r 0 (proj ⌊High.M (blocks j).P.curr⌋₊ f))) ≤ A*(1+(L:ℝ)/kStar (blocks j).P.curr)) :
    QuietCertificate hw := by
  have ht : ∀ᶠ j in atTop, (blocks j).t ≤ min (Shell.small 2 C r) 1 :=
    (blocks_t_zero.eventually (gt_mem_nhds (lt_min hS zero_lt_one))).mono
      fun _ hj => hj.le
  let B := gainCost r
  let F := Transfer.largestFactor 2 1 r 0
  let J := 2*(2:ℝ)^r*(2*Real.pi)^2
  let M := 1+Window.outsideCost r+B*(3*A+Central.truncConstant)+F*(B+J)
  have hB := gainCost_pos r
  have hF := Transfer.largestFactor_pos 2 1 r 0
  have hJ : 0 ≤ J := by unfold J; positivity
  have hT := Central.trunc_pos
  have hO := Window.outsideCost_pos r
  have h₁ : 1 ≤ M := by
    unfold M
    nlinarith only [hO.le,mul_nonneg hB.le (add_nonneg (by positivity : 0 ≤ 3*A) hT.le),mul_nonneg hF.le (add_nonneg hB.le hJ)]
  have h₂ : Window.outsideCost r ≤ M := by
    unfold M
    nlinarith only [mul_nonneg hB.le (add_nonneg (by positivity : 0 ≤ 3*A) hT.le),mul_nonneg hF.le (add_nonneg hB.le hJ)]
  have h₃ : B*(3*A+Central.truncConstant) ≤ M := by
    unfold M
    nlinarith only [hO.le,mul_nonneg hF.le (add_nonneg hB.le hJ)]
  have h₄ : F*(B+J) ≤ M := by
    unfold M
    nlinarith only [hO.le,mul_nonneg hB.le (add_nonneg (by positivity : 0 ≤ 3*A) hT.le)]
  refine ⟨M,zero_lt_one.trans_le h₁,?_⟩
  filter_upwards [hnear,ht,cubic_bracket_eventually] with j hj ht' hgeo
  intro hq
  let b := blocks j
  let N := b.cutoff
  let w := window hw N
  have hkt : N+1=b.k := b.cutoff_succ
  have htS := ht'.trans (min_le_left _ _)
  have ht₁ := ht'.trans (min_le_right _ _)
  have htp : 0 < b.t := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (b.P_valid.1.trans_le b.P_valid.2)) _
  have hn : 0 < uIndex j := by unfold uIndex; have := words_length j; omega
  have he := history_window hw h.recurrence h.before j (by rw [hkt]; exact hgeo.1)
    (by rw [hkt]; exact hgeo.2)
  have hp : w.P=b.P.curr := (congrArg CF.Pair.q he).trans (h.P j).symm
  have hQ : w.Q=b.Q.curr := (congrArg CF.Pair.Q he).trans (h.Q j).symm
  have hP₁ : 1 ≤ (b.P.curr:ℝ) := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hρ : 0 ≤ rho ω r N := by simpa using (h.data.rho_pos N).le
  have hg₀ : gain r w.P w.Q ((N:ℝ)+1) ≤ B*rho ω r N := by
    simpa only [sub_zero] using w.gain_rho h.data
  have hρQ : (w.Q:ℝ)^(2-r) ≤ (2*Real.pi)^2*rho ω r N := by
    simpa only [sub_zero] using w.Q_rho h.data
  apply w.projection_le (by simpa only [sub_zero,one_mul] using mul_le_mul_of_nonneg_right h₁ hρ)
  intro g L hg hL hLQ
  simp only [sub_zero]
  have hLg : 0 < L := Nat.zero_lt_of_lt hL
  have hLr : (0:ℝ) < L := Nat.cast_pos.mpr hLg
  have hLN : (N:ℝ)+1 ≤ L := by exact_mod_cast hL
  have hLG : gain r w.P w.Q L ≤ B*rho ω r N :=
    (gain_mono (A:=r) (first_pos N) hLN (by norm_num [r]) w.P w.Q).trans hg₀
  have hGpos : 0 ≤ gain r w.P w.Q L := by unfold gain; positivity
  let u := carrier (L:ℤ) (axis ω r 0 g)
  have hMass : 0 ≤ projectedMass w.P L u := Transfer.proj_nn _ _ _
  have hwg : 1-‖g‖/b.t ≤ 1 := sub_le_self _ (div_nonneg (norm_nonneg _) htp.le)
  apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hGpos hwg) hMass).trans
  by_cases hIn : w.InRange r L
  · have hpL : b.P.curr ≤ L := hp ▸ hIn.lo
    have hLQ' : L ≤ b.Q.curr := hLQ.trans_eq hQ
    have hgL : proj L g=g :=
      (congrArg (proj L) hg.2.2.symm).trans ((proj_embed hL.le g).trans hg.2.2)
    by_cases hFar : lStar b.P.curr ≤ (L:ℝ)
    · have hBound := Transfer.largest h.data reg (show w.InRange (r-0) L by simpa using hIn)
        hg.1 htS hg.2.2
      have hu := (finite_prefix reg hw (show 0 ≤ (0:ℝ) from le_rfl) hLg (hg.1.trans htS) hgL).1
      have hM := SparsePairs.projected_residue (L:=L)
        ((mem_carrier hu.mem (by positivity) (L:ℤ)).restrict (by positivity : 0 ≤ (1/32:ℝ)/L)).1 hBound
      have hCurv := history_curvature h.data w b hn (h.U j) (h.P j) (h.Q j) he
      have hAmp : b.t*(L:ℝ)*w.curvature r ≤ (L:ℝ)*(4*(b.P.curr:ℝ)^(0.495:ℝ)) := by
        exact (mul_le_mul (mul_le_mul_of_nonneg_right ht₁ hLr.le) hCurv
          (w.curvature_pos hw r).le (by positivity)).trans_eq (by ring)
      have hTerm := SparsePairs.far_score_bound hP₁ w.Qpos (hQ ▸ b.Q_bounds.2) hFar
      rw [← hp] at hTerm
      have hTerm' : gain r w.P w.Q L*(Real.sqrt (b.t*(L:ℝ)*w.curvature r)/w.P) ≤ J*rho ω r N := by
        refine (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hAmp) w.Ppos.le) hGpos).trans ?_
        rw [← hp] at *
        exact hTerm.trans ((mul_le_mul_of_nonneg_left hρQ (by positivity)).trans_eq (by unfold J; ring))
      have hb : gain r w.P w.Q L*(1+Real.sqrt (b.t*(L:ℝ)*w.curvature r)/w.P) ≤
          (B+J)*rho ω r N := by rw [mul_add,mul_one,add_mul]; exact add_le_add hLG hTerm'
      change gain r w.P w.Q L * projectedMass w.P L u ≤ M*rho ω r N
      apply (mul_le_mul_of_nonneg_left hM hGpos).trans
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hb hF.le).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h₄ hρ))
    · have hL' := (le_of_not_ge hFar)
      have hm := h.truncate reg j hpL hLQ' hL' (hg.1.trans htS) (hg.1.trans ht₁) hgL
      have hNear := hj hq L (by rw [← hkt]; omega) hLQ' hL' g hgL hg.1
      have hErr := mul_le_of_le_one_right hT.le
        (Real.rpow_le_one_of_one_le_of_nonpos hP₁ (by norm_num : -(0.0365:ℝ) ≤ 0))
      have hpM : projectedMass w.P L u ≤ A*(1+(L:ℝ)/kStar b.P.curr)+Central.truncConstant := by
        rw [hp]
        exact (projected_le_central ..).trans (hm.trans (add_le_add hNear hErr))
      have hkS : 0 < kStar b.P.curr := kStar_pos (zero_lt_one.trans_le hP₁)
      have hKRatio : ((N:ℝ)+1)/kStar b.P.curr ≤ 2 := by
        apply (div_le_iff₀ hkS).mpr
        have he₀ : ((N:ℝ)+1)=(b.k:ℝ) := by exact_mod_cast hkt
        rw [he₀]
        exact b.k_bounds.2
      have hgL := gain_rpow_mono (first_pos N) hLN
        (by norm_num [r] : (1:ℝ) ≤ r+2) (w.P:ℝ) (w.Q:ℝ)
      simp only [Real.rpow_one] at hgL
      have hgRatio : gain r w.P w.Q L*((L:ℝ)/kStar b.P.curr) ≤ 2*(B*rho ω r N) := by
        rw [← mul_div_assoc]
        refine (div_le_div_of_nonneg_right hgL hkS.le).trans ?_
        rw [mul_div_assoc]
        exact (mul_le_mul hg₀ hKRatio (div_nonneg (by positivity) hkS.le)
          (mul_nonneg hB.le hρ)).trans_eq (by ring)
      have hscaled : gain r w.P w.Q L*(A*(1+(L:ℝ)/kStar b.P.curr)+Central.truncConstant) ≤
          B*(3*A+Central.truncConstant)*rho ω r N := by
        calc
          _ = A*(gain r w.P w.Q L+gain r w.P w.Q L*((L:ℝ)/kStar b.P.curr))+
              Central.truncConstant*gain r w.P w.Q L := by ring
          _ ≤ A*(B*rho ω r N+2*(B*rho ω r N))+Central.truncConstant*(B*rho ω r N) :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add hLG hgRatio) hA)
              (mul_le_mul_of_nonneg_left hLG hT.le)
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_left hpM hGpos).trans (hscaled.trans
        (mul_le_mul_of_nonneg_right h₃ hρ))
  · have ho := (w.outside h.data hL (by simpa only [sub_zero] using hIn)).2
    simp only [sub_zero] at ho
    have hc := w.projected_count h.data reg htS hg.1 hg.2.2 hL
    exact ((mul_le_mul_of_nonneg_left hc hGpos).trans ho).trans
      (mul_le_mul_of_nonneg_right h₂ hρ)

end KAM.III.History
