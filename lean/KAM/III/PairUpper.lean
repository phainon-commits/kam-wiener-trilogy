import KAM.III.PairUpperWindow
import KAM.II.EffectiveMaximum

noncomputable section
namespace KAM.III
open KAM.I KAM.II Filter
open Wiener (X proj)

theorem actualJ_sparse_le {ω C t : ℝ} {N : ℕ}
    {U D : ℝ} (a : ArithmeticRegime ω 2 1 C r 0 t U D) :
    actualJ ω r 0 N (Sparse 1) t ≤ actualJ ω r 0 N (fun _ => True) t := by
  obtain ⟨M,hM⟩ := actual_bounded a.data a.regime a.pos a.small
  unfold actualJ Recovery.J
  have hne : (Recovery.budgets (Shell.actual ω r 0) (proj N) (fun _ => True) t).Nonempty :=
    ⟨M,fun _ => 0,fun f hf => by rw [sub_zero]; exact hM f hf.1⟩
  have hb : BddBelow (Recovery.budgets (Shell.actual ω r 0) (proj N) (Sparse 1) t) := by
    refine ⟨0,?_⟩
    rintro x ⟨A,hA⟩
    exact (norm_nonneg _).trans (hA 0 ⟨by simpa using a.pos.le,by simpa using sparse_zero 1⟩)
  apply le_csInf hne
  rintro x ⟨A,hA⟩
  exact csInf_le hb ⟨A,fun f hf => hA f ⟨hf.1,trivial⟩⟩

namespace SparsePairs
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

def projectedCompare (J : ℕ) (C₀ : ℝ) : ℝ :=
  4*2^r*(1+Window.outsideCost r)+(2*(h.Q J:ℝ)+1)+(1+C₀*(2+(2:ℝ)^r))+
    Transfer.largestFactor 2 1 r 0*(1+2*(2:ℝ)^r)

def upperCompare (J : ℕ) (C₀ : ℝ) : ℝ :=
  max (allCost 2 1 r 0*(max 1 (gainCost r)*2^r))
    (max (allCost 2 1 r 0*max 1 (2^r))
      (2*Transfer.comparison 2 1 r 0*
        (h.projectedCompare J C₀+(1+2^r+gainCost r*2^r))))

theorem upperCompare_pos (J : ℕ) (C₀ : ℝ) : 0 < h.upperCompare J C₀ := by
  unfold upperCompare
  exact (mul_pos (allCost_pos ..) (mul_pos
    (zero_lt_one.trans_le (le_max_left _ _)) (by positivity))).trans_le (le_max_left _ _)

theorem upper_risk {C U D t t₀ C₀ : ℝ} {J N : ℕ}
    (hC₀ : 0 < C₀) (ht₀ : t ≤ t₀) (ht' : t ≤ 1/4)
    (hc : ∀ j ≥ J, ∀ L : ℕ, h.P j ≤ L → (L:ℝ) ≤ lStar (h.P j) →
      ∀ G : X, proj L G = G → ‖G‖ ≤ t₀ →
      projectedMass (h.P j) L (Strip.carrier (L:ℤ) (axis ω r 0 G)) ≤
      1+C₀*(1+(L:ℝ)/kStar (h.P j))*(h.P j:ℝ)^(-c₀))
    (a : ArithmeticRegime ω 2 1 C r 0 t U D) (w : Window ω N) :
    actualB ω r 0 N (fun _ => True) t ≤ h.upperCompare J C₀ *
      (t*envelope hw ((N:ℝ)+1) t) := by
  let E := envelope hw ((N:ℝ)+1) t
  have hρ := h.envelope_rho_lower N a.pos.le ht'
  have hEnd : 0 ≤ E :=
    nonneg_of_mul_nonneg_right ((by simpa using (h.data.rho_pos N).le :
      0 ≤ rho ω r N).trans hρ) (by positivity : (0:ℝ)<2^r)
  have hpE := mul_nonneg a.pos.le hEnd
  have hcost := (allCost_pos 2 1 r 0).le
  have hlargest := a.largest_bound w (ok := fun _ => True) trivial
  simp only [sub_zero] at hlargest
  have hUpper (B : ℝ) (hB : 0 ≤ B) (hW : w.envelope r t (w.curvature r) ≤ B*E)
      (hCmp : allCost 2 1 r 0*B ≤ h.upperCompare J C₀) :
      actualB ω r 0 N (fun _ => True) t ≤ h.upperCompare J C₀*(t*E) := by
    exact (hlargest.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hW a.pos.le) hcost)).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hCmp hpE))
  by_cases hsmall : (N:ℝ)+1 ≤ w.P
  · have he := h.window_small w a.one hsmall
    apply hUpper (max 1 (gainCost r)*2^r) (by positivity) _ (le_max_left _ _)
    exact (he.trans (mul_le_mul_of_nonneg_left hρ
      (zero_le_one.trans (le_max_left _ _)))).trans_eq (by ring)
  have hpN : (w.P:ℝ) ≤ (N:ℝ)+1 := (le_of_not_ge hsmall)
  obtain ⟨hw',n,hn⟩ := w.genuine
  have heq : hw'=hw := Subsingleton.elim _ _
  subst hw'
  have hi : 1 ≤ n := by
    by_contra! hh
    have he : n=0 := by omega
    have hu := w.hi
    rw [hn,he,← CF.den_succ,h.initial] at hu
    omega
  by_cases hJ : ∃ j, n=h.index j ∨ n=h.index j+1
  · obtain ⟨j,hj|hj⟩ := hJ
    · subst n
      have hP : (h.U j:ℝ) ≤ (N:ℝ)+1 := by
        unfold Window.P at hpN
        rw [hn] at hpN
        exact hpN
      apply hUpper (max 1 (2^r)) (by positivity) _ (le_max_of_le_right (le_max_left _ _))
      exact (w.envelope_mono r a.pos.le (h.curvature_U w j hn)).trans
        (h.U_envelopes w hn a.pos.le ht' hP).2
    · subst n
      have hP : (h.P j:ℝ) ≤ (N:ℝ)+1 := by
        unfold Window.P at hpN
        rw [hn] at hpN
        exact hpN
      have hQ : (N:ℝ)+1 ≤ (h.Q j:ℝ) := by
        have hh := w.Q_ge
        unfold Window.Q at hh
        rw [hn] at hh
        exact hh
      have hO := Window.outsideCost_pos r
      have hF := Transfer.largestFactor_pos 2 1 r 0
      have hPj := (h.projection_P hC₀ a.regime hc w hn hP a.pos a.one ht₀ a.small).trans
        (mul_le_mul_of_nonneg_left (h.second_range j a.pos.le ht' hP hQ).1
          (by positivity))
      have hWj := h.P_base_bound w hn a.pos.le ht' hP
      have hcol := w.lambda_projection a.data a.regime a.pos a.small a.threshold a.one (ok := fun _ => True) trivial
      simp only [sub_zero] at hcol
      have hbill := mul_le_mul_of_nonneg_left (add_le_add hPj hWj)
        (Transfer.comparison_pos 2 1 r 0).le
      have hbound := (a.costs w (ok := fun _ => True) trivial).2.2
      apply hbound.trans
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hcol.trans hbill) a.pos.le) (by norm_num : (0:ℝ)≤2))
      exact (le_of_eq (by unfold projectedCompare; ring)).trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_right _ _)) hpE)
  have hOrd := h.ordinary_successor n hi (fun j => ⟨fun e => hJ ⟨j,Or.inl e⟩,fun e => hJ ⟨j,Or.inr e⟩⟩)
  have hw' := w.Q_gt
  unfold Window.P at hpN
  unfold Window.Q at hw'
  rw [hn] at hpN hw'
  change (CF.den hw n:ℝ) ≤ (N:ℝ)+1 at hpN
  change 8*((N:ℝ)+1) < (CF.den hw (n+1):ℝ) at hw'
  exfalso
  linarith [first_pos N]

end SparsePairs
end KAM.III
