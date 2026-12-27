import KAM.Supplement.JetSeed

/-! A full-support step of the strip bootstrap. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

theorem jet_qfive_sum (G : X) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n+1:ℕ):ℝ)^5 * jetMass G (n+1)) ≤ ‖G‖ := by
  refine le_trans ?_ (Wiener.proj_norm N G)
  rw [← jetMass_sum]
  apply Finset.sum_le_sum
  intro n _
  apply mul_le_mul_of_nonneg_right _ (jetMass_nonneg _ _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.succ_pos n)) (by norm_num [r])

theorem jet_size_of_error {ρ : ℝ} {Y Z : Seq} (hY : Mem ρ (Y-Z)) (hZ : Mem ρ Z) :
    Mem ρ Y ∧ size ρ Y ≤ size ρ (Y-Z) + size ρ Z := by
  simpa only [sub_add_cancel] using hY.add hZ

def jetLinearConstant : ℝ := 2*Real.pi*Real.exp (2*Real.pi*jetWidth)

theorem jetLinearConstant_pos : 0 < jetLinearConstant := by unfold jetLinearConstant; positivity

private theorem jet_boot_collect {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {G : X} {N : ℕ} {t : ℝ} (hG : ‖G‖ ≤ t)
    (ht : t ≤ Shell.small τ C r) {β c B : ℝ} (hβ : 0 ≤ β) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (m : Seq) (v : ℕ → ℝ) (hv : ∀ n < N, 0 ≤ v n)
    (hcol : ∀ n < N, ∀ a ∈ Set.Icc (0:ℝ) 1,
      let Y := Coeff.diagonal m (Jet.unpack 0 (column ω r 0 (jetPrefix G n a) (jetStep G n)))
      Mem (β/((n+1:ℕ):ℝ)) Y ∧ size (β/((n+1:ℕ):ℝ)) Y ≤
        jetLinearConstant*v n+c*(((n+1:ℕ):ℝ)^5*jetMass G (n+1))*B) :
    jetGood N (jetFamily ω G m (fun _ => 0)) β
      (jetLinearConstant*(∑ n ∈ Finset.range N, v n)+c*t*B) := by
  let b n := jetLinearConstant*v n+c*(((n+1:ℕ):ℝ)^5*jetMass G (n+1))*B
  have hb (i : ℕ) (hi : i < N) : 0 ≤ b i := add_nonneg
    (mul_nonneg jetLinearConstant_pos.le (hv i hi))
    (mul_nonneg (mul_nonneg hc (mul_nonneg (by positivity) (jetMass_nonneg _ _))) hB)
  have h := jet_aggregate reg hw (hG.trans ht) (N := N) m (fun _ => 0) hβ
    (b := b) hb rfl (by intro _ _; simp) (fun n hn a ha => by simpa only [sub_zero] using hcol n hn a ha)
  apply jetGood_mono _ h
  simp only [b,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((jet_qfive_sum G N).trans hG) hc) hB)

theorem jet_boot_step {ω γ C : ℝ} (reg : Shell.Regime ω 2 γ C r)
    (hw : Irrational ω) {G : X} {N : ℕ} {t : ℝ} (hG : ‖G‖ ≤ t)
    (ht : t ≤ Shell.small 2 C r) {α β d K B₁ B₂ : ℝ} (hd : 0 < d)
    (hgap : (α-β)/4 = d) (hβ : 0 ≤ β) (hα : α ≤ jetWidth) (hK : 0 ≤ K)
    (hc : ∀ q : ℕ, 0 < q → SingleCost ω (d/(q:ℝ)) (K*(q:ℝ)^2))
    (hU : jetGood N (jetU ω G) α B₁) (hV : jetGood N (jetV ω G) α B₂)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    let c₁ := Real.exp (4*Real.pi)*(4960/d+120)*K^2
    let c₂ := jetEdgeConstant d K γ
    jetGood N (jetU ω G) β (jetLinearConstant*jetA ω G N+c₁*t*B₁) ∧
      jetGood N (jetV ω G) β (jetLinearConstant*jetC ω G N+c₂*t*B₂) := by
  let c₁ := Real.exp (4*Real.pi)*(4960/d+120)*K^2
  let c₂ := jetEdgeConstant d K γ
  have hβα : β < α := by linarith
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hγ := reg.gamma
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂,jetEdgeConstant]; positivity
  have hExp : Real.exp (2*Real.pi*β) ≤ Real.exp (2*Real.pi*jetWidth) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hβα.le.trans hα) (by positivity))
  have hAU := jet_boot_collect reg hw (N := N) hG ht hβ hc₁ hB₁ (fun _ => 1) (jetATerm ω G)
    (fun i _ => jetATerm_nonneg _ _ _) (fun n hn a ha => ?_)
  · have hAV := jet_boot_collect reg hw (N := N) hG ht hβ hc₂ hB₂ (jetEdgeMode ω) (jetCTerm ω G)
      (fun i _ => jetCTerm_nonneg _ _ _) (fun n hn a ha => ?_)
    · exact ⟨by simpa only [jetGood,jetFamily,jetId_apply,sub_zero,jetU,jetA] using hAU,
        by simpa only [jetGood,jetFamily,jetEdgeMode_apply,sub_zero,jetV,jetU,jetC] using hAV⟩
    · let q := ((n+1:ℕ):ℝ)
      have h := jet_scaled_edge reg hw (hG.trans ht) n ha hβ hβα hα hK
        (by rw [hgap]; exact @hc (n+1) (Nat.succ_pos n))
        (hV n a hn ha).1 (hV n a hn ha).2
      let F := Jet.unpack r (jetStep G n)
      let Y := D (edgeDifference ω (Jet.unpack 0 (column ω r 0 (jetPrefix G n a) (jetStep G n))))
      let Z := D (solveMinus ω F)
      have h' : Mem (β/q) (Y-Z) ∧ size (β/q) (Y-Z) ≤
          jetEdgeConstant ((α-β)/4) K γ * jetMass G (n+1)*q^5*B₂ := by
        simpa only [Y,Z,F,D,map_sub,q] using h
      rw [hgap] at h'
      have hZ := jetStep_edgeLinear_mem ω (β/q) G n
      have hZB := jetStep_edgeLinear_size ω (β/q) G n
      rw [jetStep_scale_weight] at hZB
      have hz : size (β/q) Z ≤ jetLinearConstant*jetCTerm ω G n := by
        rw [show size (β/q) Z = _ from hZB]
        have hN := mul_le_mul_of_nonneg_right hExp
          (show 0 ≤ (2*Real.pi*((n:ℝ)+1)*(chord ω (n+1:ℕ))⁻¹)*jetMass G (n+1) from
            mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (norm_nonneg _))) (jetMass_nonneg _ _))
        unfold jetLinearConstant jetCTerm
        nlinarith only [hN]
      simp only [jetEdgeMode_apply]
      have hY := jet_size_of_error h'.1 hZ
      exact ⟨hY.1,hY.2.trans ((add_le_add h'.2 hz).trans_eq (by dsimp [c₂,q]; ring))⟩
  · let q := ((n+1:ℕ):ℝ)
    have h := (jet_scaled_displacement reg hw (hG.trans ht) n ha hβ hβα hα
      (by rw [hgap]; exact @hc (n+1) (Nat.succ_pos n))
      (hU n a hn ha).1 (hU n a hn ha).2).1
    let F := Jet.unpack r (jetStep G n)
    let Y := Jet.unpack 0 (column ω r 0 (jetPrefix G n a) (jetStep G n))
    let Z := flat ω F
    have h' : Mem (β/q) (Y-Z) ∧ size (β/q) (Y-Z) ≤
        (Real.exp (4*Real.pi)*(4960/((α-β)/4)+120))*(K*q^2)^2*jetMass G (n+1)*q*B₁ := h
    rw [hgap] at h'
    have hZ := jetStep_flat_mem ω (β/q) G n
    have hZB := jetStep_flat_size ω (β/q) G n
    rw [jetStep_scale_weight] at hZB
    have hz : size (β/q) Z ≤ jetLinearConstant*jetATerm ω G n := by
      rw [show size (β/q) Z = _ from hZB]
      have hh := jetATerm_nonneg ω G n
      have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.two_le_pi]
      have he := mul_le_mul_of_nonneg_right hExp hh
      refine (show _ ≤ Real.exp (2*Real.pi*jetWidth)*jetATerm ω G n by
        unfold jetATerm at he ⊢; nlinarith only [he]).trans ?_
      unfold jetLinearConstant
      simpa only [mul_assoc] using le_mul_of_one_le_left
        (mul_nonneg (Real.exp_pos (2*Real.pi*jetWidth)).le hh) hπ
    simp only [jetId_apply]
    have hY := jet_size_of_error h'.1 hZ
    exact ⟨hY.1,hY.2.trans ((add_le_add h'.2 hz).trans_eq (by dsimp [c₁,q]; ring))⟩

end KAM.Supplement
