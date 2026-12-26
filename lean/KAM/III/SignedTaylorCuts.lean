import KAM.III.SignedSecant
import KAM.III.VariationTaylor

noncomputable section
namespace KAM.III
open Finset Polynomial Set

def rootCuts (p : ℝ[X]) : Finset ℝ := p.roots.toFinset

def signedTaylorCuts (p : ℝ[X]) (T D : ℝ) : Finset ℝ :=
  rootCuts (p-C T) ∪ rootCuts (p+C T) ∪
    rootCuts (p.derivative-C D) ∪ rootCuts (p.derivative+C D)

theorem signedTaylorCuts_card (p : ℝ[X]) (T D : ℝ) :
    (signedTaylorCuts p T D).card ≤ 4*p.natDegree := by
  have h (q : ℝ[X]) : (rootCuts q).card ≤ q.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have h₁ : (p-C T).natDegree ≤ p.natDegree :=
    (natDegree_sub_le_of_le (p := p) (q := C T) le_rfl
      (by rw [natDegree_C])).trans_eq (max_eq_left (Nat.zero_le p.natDegree))
  have h₂ : (p+C T).natDegree ≤ p.natDegree :=
    (natDegree_add_le_of_le (p := p) (q := C T) le_rfl
      (by rw [natDegree_C])).trans_eq (max_eq_left (Nat.zero_le p.natDegree))
  have hd := (Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _)
  have h₃ : (p.derivative-C D).natDegree ≤ p.natDegree :=
    (natDegree_sub_le_of_le (p := p.derivative) (q := C D) hd
      (by rw [natDegree_C])).trans_eq (max_eq_left (Nat.zero_le p.natDegree))
  have h₄ : (p.derivative+C D).natDegree ≤ p.natDegree :=
    (natDegree_add_le_of_le (p := p.derivative) (q := C D) hd
      (by rw [natDegree_C])).trans_eq (max_eq_left (Nat.zero_le p.natDegree))
  have H₁ := (h _).trans h₁
  have H₂ := (h _).trans h₂
  have H₃ := (h _).trans h₃
  have H₄ := (h _).trans h₄
  have HH := Finset.card_union_le (rootCuts (p-C T) ∪ rootCuts (p+C T) ∪
    rootCuts (p.derivative-C D)) (rootCuts (p.derivative+C D))
  have HH' := Finset.card_union_le (rootCuts (p-C T) ∪ rootCuts (p+C T))
    (rootCuts (p.derivative-C D))
  have HH'' := Finset.card_union_le (rootCuts (p-C T)) (rootCuts (p+C T))
  unfold signedTaylorCuts
  omega

def cutRank (C : Finset ℝ) (x : ℝ) : ℕ := (C.filter (· < x)).card

theorem cutRank_le (C : Finset ℝ) (x : ℝ) : cutRank C x ≤ C.card :=
  card_le_card (filter_subset _ _)

theorem cutRank_mono (C : Finset ℝ) : Monotone (cutRank C) := by
  intro x y h
  exact card_le_card (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,
    (mem_filter.mp hz).2.trans_le h⟩)

theorem cutRank_interval {C : Finset ℝ} {x y : ℝ} (hxy : x ≤ y) (he : cutRank C x=cutRank C y)
    (hy : y ∉ C) : ∀ t ∈ Set.Icc x y, t ∉ C := by
  have hsub : C.filter (· < x) ⊆ C.filter (· < y) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans_le hxy⟩
  have hEq := eq_of_subset_of_card_le hsub he.ge
  intro t ht hc
  have hty : t < y := lt_of_le_of_ne ht.2 (by intro h; exact hy (h ▸ hc))
  have hf : t ∈ C.filter (· < y) := mem_filter.mpr ⟨hc,hty⟩
  rw [← hEq] at hf
  exact (not_lt_of_ge ht.1) (mem_filter.mp hf).2

theorem poly_root_free_sign {p : ℝ[X]} {a b : ℝ}
    (h : ∀ x ∈ Set.Icc a b, x ∉ rootCuts p) :
    (∀ x ∈ Set.Icc a b, p.eval x ≤ 0) ∨ (∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) := by
  by_cases hp : p=0
  · left
    simp [hp]
  have hz (x : ℝ) (hx : x ∈ Set.Icc a b) : p.eval x ≠ 0 :=
    fun he => h x hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr he))
  by_cases ha : 0 < p.eval a
  · right
    intro x hx
    by_contra! hneg
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hx.1 p.continuous.continuousOn
      (show (0:ℝ) ∈ Set.Icc (p.eval x) (p.eval a) from ⟨hneg.le,ha.le⟩)
    exact hz t ⟨ht.1,ht.2.trans hx.2⟩ he
  · left
    intro x hx
    by_contra! hpos
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hx.1 p.continuous.continuousOn
      (show (0:ℝ) ∈ Set.Icc (p.eval a) (p.eval x) from ⟨le_of_not_gt ha,hpos.le⟩)
    exact hz t ⟨ht.1,ht.2.trans hx.2⟩ he

theorem signedTaylor_region {p : ℝ[X]} {T D a b : ℝ} (hab : a ≤ b) (hD : 0 < D)
    (hb : b ∉ signedTaylorCuts p T D)
    (he : cutRank (signedTaylorCuts p T D) a=cutRank (signedTaylorCuts p T D) b) :
    (∀ x ∈ Set.Icc a b, T ≤ |p.eval x|) ∨
      ((∀ x ∈ Set.Icc a b, |p.eval x| ≤ T) ∧
        ((∀ x ∈ Set.Icc a b, |p.derivative.eval x| ≤ D) ∨ b-a ≤ 2*T/D)) := by
  have hroot := cutRank_interval hab he hb
  have h₁ := poly_root_free_sign (p := p-C T) (fun x hx hs => hroot x hx (by
    unfold signedTaylorCuts
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hs)))))))
  have h₂ := poly_root_free_sign (p := p+C T) (fun x hx hs => hroot x hx (by
    unfold signedTaylorCuts
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hs)))))))
  have h₃ := poly_root_free_sign (p := p.derivative-C D) (fun x hx hs => hroot x hx (by
    unfold signedTaylorCuts
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hs)))))
  have h₄ := poly_root_free_sign (p := p.derivative+C D) (fun x hx hs => hroot x hx (by
    unfold signedTaylorCuts
    exact mem_union.mpr (Or.inr hs)))
  simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_C] at h₁ h₂ h₃ h₄
  rcases h₁ with h₁|h₁
  · rcases h₂ with h₂|h₂
    · exact Or.inl (fun x hx => le_trans (by linarith [h₂ x hx]) (neg_le_abs _))
    · right
      have hval (x : ℝ) (hx : x ∈ Set.Icc a b) : |p.eval x| ≤ T :=
        abs_le.mpr ⟨by linarith [h₂ x hx],by linarith [h₁ x hx]⟩
      refine ⟨hval,?_⟩
      have hlo : a ∈ Set.Icc a b := ⟨le_rfl,hab⟩
      have hhi : b ∈ Set.Icc a b := ⟨hab,le_rfl⟩
      rcases h₃ with h₃|h₃
      · rcases h₄ with h₄|h₄
        · right
          have hsec : p.eval b-p.eval a ≤ (-D)*(b-a) := by
            let q := fun x => -(p.eval x)
            have hc : ∀ x ∈ Set.Icc a b, HasDerivAt q (-(p.derivative.eval x)) x :=
              fun x _ => (polyEval_hasDerivAt p x).neg
            have hl (x : ℝ) (hx : x ∈ Set.Icc a b) : D ≤ -(p.derivative.eval x) := by linarith [h₄ x hx]
            have Hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
              (fun x hx => (((hc x hx).sub (((hasDerivAt_id x).const_mul D))).continuousAt).continuousWithinAt)
              (fun x hx => ((hc x (interior_subset hx)).sub ((hasDerivAt_id x).const_mul D)).differentiableAt.differentiableWithinAt)
              (by
                intro x hx
                have hx' := interior_subset hx
                rw [((hc x hx').sub ((hasDerivAt_id x).const_mul D)).deriv,mul_one]
                linarith [hl x hx'])
            have H := Hm hlo hhi hab
            change -p.eval a-D*a ≤ -p.eval b-D*b at H
            linarith only [H]
          apply (le_div_iff₀ hD).2
          nlinarith only [hsec,(abs_le.mp (hval a hlo)).2,(abs_le.mp (hval b hhi)).1]
        · exact Or.inl (fun x hx => abs_le.mpr ⟨by linarith [h₄ x hx],by linarith [h₃ x hx]⟩)
      · right
        have hsec : D*(b-a) ≤ p.eval b-p.eval a := by
          have Hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
            (fun x _ => (((polyEval_hasDerivAt p x).sub ((hasDerivAt_id x).const_mul D)).continuousAt).continuousWithinAt)
            (fun x _ => ((polyEval_hasDerivAt p x).sub ((hasDerivAt_id x).const_mul D)).differentiableAt.differentiableWithinAt)
            (by
              intro x hx
              have hx' := interior_subset hx
              rw [((polyEval_hasDerivAt p x).sub ((hasDerivAt_id x).const_mul D)).deriv,mul_one]
              linarith [h₃ x hx'])
          have H := Hm hlo hhi hab
          change p.eval a-D*a ≤ p.eval b-D*b at H
          linarith only [H]
        apply (le_div_iff₀ hD).2
        nlinarith only [hsec,(abs_le.mp (hval a hlo)).1,(abs_le.mp (hval b hhi)).2]
  · exact Or.inl (fun x hx => le_trans (by linarith [h₁ x hx]) (le_abs_self _))

end KAM.III
