import KAM.III.BrightPartition
import KAM.III.SignedTaylorCuts

/-! Polynomial level cuts and control on the resulting closed subintervals. -/
noncomputable section
namespace KAM.III.Bright
open Set Finset Polynomial MeasureTheory

theorem root_free_sign {p : ℝ[X]} {a b : ℝ}
    (h : ∀ u ∈ Ioo a b, u ∉ rootCuts p) :
    (∀ u ∈ Set.Icc a b, 0 ≤ p.eval u) ∨ (∀ u ∈ Set.Icc a b, p.eval u ≤ 0) := by
  by_cases hp : p=0
  · exact Or.inl (by simp [hp])
  have hn (u : ℝ) (hu : u ∈ Ioo a b) : p.eval u ≠ 0 := fun eq =>
    h u hu (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr eq))
  by_contra! hf
  obtain ⟨x,hx,hxneg⟩ := hf.1
  obtain ⟨y,hy,hypos⟩ := hf.2
  rcases le_total x y with hxy|hyx
  · obtain ⟨z,hz,hzero⟩ := intermediate_value_Icc hxy p.continuous.continuousOn
      (show (0:ℝ) ∈ Set.Icc (p.eval x) (p.eval y) from ⟨hxneg.le,hypos.le⟩)
    have h₁ : x < z := lt_of_le_of_ne hz.1 (by rintro rfl; exact hxneg.ne hzero)
    have h₂ : z < y := lt_of_le_of_ne hz.2 (by rintro rfl; exact hypos.ne' hzero)
    exact hn z ⟨hx.1.trans_lt h₁,h₂.trans_le hy.2⟩ hzero
  · obtain ⟨z,hz,hzero⟩ := intermediate_value_Icc' hyx p.continuous.continuousOn
      (show (0:ℝ) ∈ Set.Icc (p.eval x) (p.eval y) from ⟨hxneg.le,hypos.le⟩)
    have h₁ : y < z := lt_of_le_of_ne hz.1 (by rintro rfl; exact hypos.ne' hzero)
    have h₂ : z < x := lt_of_le_of_ne hz.2 (by rintro rfl; exact hxneg.ne hzero)
    exact hn z ⟨hy.1.trans_lt h₁,h₂.trans_le hx.2⟩ hzero

def levelCuts (p : ℝ[X]) (T : ℝ) : Finset ℝ :=
  (rootCuts (p-C (3*T/2)) ∪ rootCuts (p+C (3*T/2))) ∪
    (rootCuts (p-C (7*T)) ∪ rootCuts (p+C (7*T))) ∪ rootCuts p.derivative

theorem rootCuts_card (p : ℝ[X]) : (rootCuts p).card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

theorem levelCuts_card (p : ℝ[X]) (T : ℝ) (hp : p.natDegree ≤ 4) :
    (levelCuts p T).card ≤ 20 := by
  have hsub (t : ℝ) : (rootCuts (p-C t)).card ≤ p.natDegree :=
    (rootCuts_card _).trans ((natDegree_sub_le_of_le (p:=p) (q:=C t) le_rfl
      (by rw [natDegree_C])).trans_eq (max_eq_left (Nat.zero_le _)))
  have hadd (t : ℝ) : (rootCuts (p+C t)).card ≤ p.natDegree :=
    (rootCuts_card _).trans ((natDegree_add_le_of_le (p:=p) (q:=C t) le_rfl
      (by rw [natDegree_C])).trans_eq (max_eq_left (Nat.zero_le _)))
  have hd := (rootCuts_card p.derivative).trans ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _))
  let S := rootCuts (p-C (3*T/2)) ∪ rootCuts (p+C (3*T/2))
  let R := rootCuts (p-C (7*T)) ∪ rootCuts (p+C (7*T))
  have hS := card_union_le (rootCuts (p-C (3*T/2))) (rootCuts (p+C (3*T/2)))
  have hR := card_union_le (rootCuts (p-C (7*T))) (rootCuts (p+C (7*T)))
  change S.card ≤ _ at hS
  change R.card ≤ _ at hR
  have hs₁ := hsub (3*T/2)
  have hs₂ := hadd (3*T/2)
  have hr₁ := hsub (7*T)
  have hr₂ := hadd (7*T)
  have hU := card_union_le S R
  have hV := card_union_le (S ∪ R) (rootCuts p.derivative)
  change (S ∪ R ∪ rootCuts p.derivative).card ≤ 20
  omega

theorem levelCuts_mem_left {p : ℝ[X]} {T x : ℝ} (h : x ∈ rootCuts (p-C (3*T/2))) :
    x ∈ levelCuts p T :=
  mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inl h)))))

theorem levelCuts_mem_right {p : ℝ[X]} {T x : ℝ} (h : x ∈ rootCuts (p+C (3*T/2))) :
    x ∈ levelCuts p T :=
  mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inr h)))))

theorem levelCuts_mem_upper {p : ℝ[X]} {T x : ℝ} (h : x ∈ rootCuts (p-C (7*T))) :
    x ∈ levelCuts p T :=
  mem_union.mpr (.inl (mem_union.mpr (.inr (mem_union.mpr (.inl h)))))

theorem levelCuts_mem_lower {p : ℝ[X]} {T x : ℝ} (h : x ∈ rootCuts (p+C (7*T))) :
    x ∈ levelCuts p T :=
  mem_union.mpr (.inl (mem_union.mpr (.inr (mem_union.mpr (.inr h)))))

theorem levelCuts_band {p : ℝ[X]} {a b T x : ℝ} (_hT : 0 < T)
    (hfree : ∀ u ∈ Ioo a b, u ∉ levelCuts p T) (hx : x ∈ Set.Icc a b)
    (hl : 3*T/2 < |p.eval x|) (hu : |p.eval x| < 7*T) :
    ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      ∀ u ∈ Set.Icc a b, 3*T/2 ≤ σ*p.eval u ∧ σ*p.eval u ≤ 7*T := by
  rcases le_total 0 (p.eval x) with h|h
  · rw [abs_of_nonneg h] at hl hu
    have h₁ := root_free_sign (p:=p-C (3*T/2)) fun u hu hr => hfree u hu (levelCuts_mem_left hr)
    have h₂ := root_free_sign (p:=p-C (7*T)) fun u hu hr => hfree u hu (levelCuts_mem_upper hr)
    simp only [eval_sub,eval_C] at h₁ h₂
    have h₁' := h₁.resolve_right fun H => by linarith only [H x hx,hl]
    have h₂' := h₂.resolve_left fun H => by linarith only [H x hx,hu]
    exact ⟨1,Or.inl rfl,fun u hu => by rw [one_mul]; exact ⟨by linarith [h₁' u hu],by linarith [h₂' u hu]⟩⟩
  · rw [abs_of_nonpos h] at hl hu
    have h₁ := root_free_sign (p:=p+C (3*T/2)) fun u hu hr => hfree u hu (levelCuts_mem_right hr)
    have h₂ := root_free_sign (p:=p+C (7*T)) fun u hu hr => hfree u hu (levelCuts_mem_lower hr)
    simp only [eval_add,eval_C] at h₁ h₂
    have h₁' := h₁.resolve_left fun H => by linarith only [H x hx,hl]
    have h₂' := h₂.resolve_right fun H => by linarith only [H x hx,hu]
    exact ⟨-1,Or.inr rfl,fun u hu => by rw [neg_one_mul]; exact ⟨by linarith [h₁' u hu],by linarith [h₂' u hu]⟩⟩

theorem polynomial_arc_variation {p : ℝ[X]} {a b D : ℝ} (hab : a ≤ b)
    (hfree : ∀ u ∈ Ioo a b, u ∉ rootCuts p.derivative)
    (hval : ∀ u ∈ Set.Icc a b, |p.eval u| ≤ D) :
    (∫ u in a..b, |p.derivative.eval u|) ≤ 2*D := by
  have h := root_free_sign hfree
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ Set.uIcc a b) => polyEval_hasDerivAt p x)
    (p.derivative.continuous.intervalIntegrable (μ:=volume) a b)
  have hh (x) (hx : x ∈ Set.Icc a b) := abs_le.mp (hval x hx)
  rcases h with h|h
  · have he : (∫ u in a..b, |p.derivative.eval u|) = ∫ u in a..b, p.derivative.eval u := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact abs_of_nonneg (h x (by simpa [Set.uIcc_of_le hab] using hx))
    rw [he,hint]
    linarith only [(hh a ⟨le_rfl,hab⟩).1,(hh b ⟨hab,le_rfl⟩).2]
  · have he : (∫ u in a..b, |p.derivative.eval u|) = ∫ u in a..b, -p.derivative.eval u := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact abs_of_nonpos (h x (by simpa [Set.uIcc_of_le hab] using hx))
    rw [he,intervalIntegral.integral_neg,hint]
    linarith only [(hh a ⟨le_rfl,hab⟩).2,(hh b ⟨hab,le_rfl⟩).1]

end KAM.III.Bright
