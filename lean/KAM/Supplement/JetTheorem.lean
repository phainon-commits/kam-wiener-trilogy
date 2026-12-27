import KAM.Supplement.JetExponent

/-! Physical displacement and the two first-derivative comparisons. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III Filter
open scoped Topology
open Wiener (X proj)

def jetPlusMode (ω : ℝ) (i : ℤ) : ℂ := if i = 0 then 0 else (symbol ω i)⁻¹

def jetFlatPrimeMode (ω : ℝ) (i : ℤ) : ℂ := -(mode i*jetPlusMode ω i*jetPlusMode (-ω) i)

def jetLinearEdgeMode (ω : ℝ) (i : ℤ) : ℂ := -(mode i*jetPlusMode (-ω) i)

theorem jet_flat_prime (ω : ℝ) (u : Seq) :
    Coeff.diagonal (jetFlatPrimeMode ω) u = D (flat ω u) := by
  funext i
  simp only [jetFlatPrimeMode,jetPlusMode,flat,inverse,Bool.false_eq_true,if_false,if_true,
    solvePlus,solveMinus,D,Coeff.invertOffZero,Coeff.diagonal_apply,Pi.neg_apply]
  ring

theorem jet_edge_prime (ω : ℝ) (u : Seq) :
    Coeff.diagonal (jetLinearEdgeMode ω) u = D (solveMinus ω u) := by
  funext i
  simp only [jetLinearEdgeMode,jetPlusMode,solvePlus,solveMinus,D,Coeff.invertOffZero,
    Coeff.diagonal_apply,Pi.neg_apply]
  ring

theorem jet_physical_prefixes {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖ ≤ rad (sp.P j) →
      let N := cut (sp.P j)
      let u := jetU ω G
      let v := jetV ω G
      (jetGood N u 0 (K*jetA ω G N)) ∧
      (jetGood N (fun n a => D (u n a-flat ω (Jet.unpack r (jetPrefix G n a)))) 0
        (K*(sp.P j:ℝ)^(0.491:ℝ)*jetA ω G N)) ∧
      (jetGood N (fun n a => v n a-D (solveMinus ω (Jet.unpack r (jetPrefix G n a)))) 0
        (K*rad (sp.P j)*jetC ω G N)) := by
  obtain ⟨K₀,hK₀,hU⟩ := jet_uniform_crossover sp reg
  obtain ⟨K₁,hK₁,hRefined⟩ := jet_refined_single sp
  obtain ⟨K₂,hK₂,hGlobal⟩ := jet_global_single sp (c := 1/512) (by norm_num)
  let c₁ := (Real.exp (4*Real.pi)*(4960/(1/512:ℝ)+120)/(1/512:ℝ))*K₁^2
  let c₂ := jetEdgeConstant (1/512) K₂ 1
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂,jetEdgeConstant]; positivity
  let K := K₀+4*c₁*K₀+c₂*K₀
  have hK : 0 < K := by positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hU, Profile.crossover_bracket sp,
    (tendsto_order.mp (jet_rad_tendsto sp)).2 _ (Shell.small_pos 2 reg.positive r)] with j hU hCut ht
  intro G hG
  let P : ℝ := sp.P j
  let N := cut (sp.P j)
  let A := jetA ω G N
  let E := jetC ω G N
  have hA : 0 ≤ A := jetA_nonneg _ _ _
  have hE : 0 ≤ E := jetC_nonneg _ _ _
  have hP : 0 < P := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hPQ : (sp.Q j:ℝ) ≤ 2*P^(1.72:ℝ) := (sp.Q_bounds j).2
  have hNQ : N ≤ sp.Q j := (Nat.sub_le _ _).trans hCut.2
  have hSmall := hG.trans ht.le
  have hWU := (hU G hG).1
  have hWV := (hU G hG).2
  have hT (n : ℕ) (hn : n < N) : ((n+1:ℕ):ℝ) ≤ 2*(sp.Q j:ℝ) := by
    have hle : (n+1:ℕ) ≤ sp.Q j := (Nat.succ_le_of_lt hn).trans hNQ
    exact (Nat.cast_le.mpr hle).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  let b₁ n := 4*c₁*P^(0.495:ℝ)*(((n+1:ℕ):ℝ)^r*jetMass G (n+1))*(K₀*A)
  let b₂ n := c₂*(((n+1:ℕ):ℝ)^5*jetMass G (n+1))*(K₀*E)
  have hb₁ (n : ℕ) : 0 ≤ b₁ n := by
    have h := jetMass_nonneg G (n+1)
    dsimp [b₁]
    positivity
  have hb₂ (n : ℕ) : 0 ≤ b₂ n := by
    have h := jetMass_nonneg G (n+1)
    dsimp [b₂]
    positivity
  have hgap : ((1/128:ℝ)-0)/4=1/512 := by norm_num
  have hReal : jetGood N (jetU ω G) 0 (K*A) := by
    intro n a hn ha
    have h := hWU n a hn ha
    have hl : 0 ≤ (1/128:ℝ)/((n+1:ℕ):ℝ) := by positivity
    have hKadd : 0 ≤ 4*c₁*K₀+c₂*K₀ := by positivity
    have hb : K₀*A ≤ K*A := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [hKadd]) hA
    simpa only [zero_div] using ⟨(h.1.restrict hl).1,(h.1.restrict hl).2.trans (h.2.trans hb)⟩
  have hu := jet_aggregate reg hw hSmall (N := N) mode
    (fun g => Coeff.diagonal (jetFlatPrimeMode ω) (Jet.unpack r g)) (c := 0) le_rfl (b := b₁)
    (fun n _ => hb₁ n) (jet_linear_ref_zero _) (jet_linear_ref_path G _) (fun n hn a ha => ?_)
  · have hv := jet_aggregate reg hw hSmall (N := N) (jetEdgeMode ω)
      (fun g => Coeff.diagonal (jetLinearEdgeMode ω) (Jet.unpack r g)) (c := 0) le_rfl (b := b₂)
      (fun n _ => hb₂ n) (jet_linear_ref_zero _) (jet_linear_ref_path G _) (fun n hn a ha => ?_)
    · refine ⟨hReal,jetGood_mono (B := ∑ n ∈ Finset.range N, b₁ n) ?_ ?_,
        jetGood_mono (B := ∑ n ∈ Finset.range N, b₂ n) ?_ ?_⟩
      · simp only [b₁,← Finset.mul_sum,← Finset.sum_mul,jetMass_sum]
        have hProj := (Wiener.proj_norm N G).trans hG
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProj (by positivity))
          (mul_nonneg hK₀.le hA)).trans ?_
        change 4*c₁*P^(0.495:ℝ)*P^(-0.004:ℝ)*(K₀*A) ≤ K*P^(0.491:ℝ)*A
        rw [mul_assoc (4*c₁),← Real.rpow_add hP,show (0.495:ℝ)+(-0.004)=0.491 by norm_num]
        have hKadd : 0 ≤ c₂*K₀ := by positivity
        have hKK : 4*c₁*K₀ ≤ K := by dsimp [K]; linarith only [hKadd,hK₀]
        have hh := mul_le_mul_of_nonneg_right hKK (show 0 ≤ P^(0.491:ℝ)*A by positivity)
        nlinarith only [hh]
      · intro n a hn ha
        have h := hu n a hn ha
        rw [jetFamily,jet_flat_prime] at h
        simpa only [jetU,D,map_sub] using h
      · simp only [b₂,← Finset.mul_sum,← Finset.sum_mul]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((jet_qfive_sum G N).trans hG) hc₂)
          (mul_nonneg hK₀.le hE)).trans ?_
        have hKadd : 0 ≤ 4*c₁*K₀ := by positivity
        have hKK : c₂*K₀ ≤ K := by dsimp [K]; linarith only [hKadd,hK₀]
        have hh := mul_le_mul_of_nonneg_right hKK
          (show 0 ≤ rad (sp.P j)*E by unfold rad Profile.crossoverT; positivity)
        nlinarith only [hh]
      · intro n a hn ha
        have h := hv n a hn ha
        rw [jetFamily,jet_edge_prime,jetEdgeMode_apply] at h
        simpa only [jetV,jetU] using h
    · have h := jet_scaled_edge reg hw hSmall n ha le_rfl (by norm_num) (by norm_num [jetWidth])
        hK₂.le (by rw [hgap]; exact @hGlobal (n+1) (Nat.succ_pos n))
        (hWV n a hn ha).1 (hWV n a hn ha).2
      simp only [jet_edge_prime,jetEdgeMode_apply,← map_sub (Coeff.diagonal mode)]
      refine ⟨h.1,h.2.trans_eq ?_⟩
      rw [hgap]
      dsimp [b₂,c₂]
      ring
  · have h := (jet_scaled_displacement reg hw hSmall n ha le_rfl (by norm_num) (by norm_num [jetWidth])
      (by rw [hgap]; exact @hRefined j (n+1) (Nat.succ_pos n) (hT n hn))
      (hWU n a hn ha).1 (hWU n a hn ha).2).2
    simp only [jet_flat_prime,← map_sub (Coeff.diagonal mode)]
    refine ⟨h.1,h.2.trans ?_⟩
    rw [hgap]
    have hBudget := jet_scale_budget (Nat.cast_pos.mp hP) (Nat.succ_pos n) hPQ
    have hcoef : 0 ≤ c₁*jetMass G (n+1)*(K₀*A) :=
      mul_nonneg (mul_nonneg hc₁ (jetMass_nonneg _ _)) (mul_nonneg hK₀.le hA)
    have hbound := mul_le_mul_of_nonneg_left hBudget hcoef
    dsimp [c₁,b₁] at hbound ⊢
    nlinarith only [hbound]

theorem physicalJets {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖ ≤ rad (sp.P j) →
      let N := cut (sp.P j)
      let u := axis ω r 0 (proj N G)
      let F := Jet.unpack r (proj N G)
      let E₁ := D (u-flat ω F)
      let E₂ := D (edgeDifference ω u-solveMinus ω F)
      (Mem 0 u ∧ size 0 u ≤ K*jetA ω G N) ∧
      (Mem 0 E₁ ∧ size 0 E₁ ≤ K*(sp.P j:ℝ)^(0.491:ℝ)*jetA ω G N) ∧
      (Mem 0 E₂ ∧ size 0 E₂ ≤ K*rad (sp.P j)*jetC ω G N) := by
  obtain ⟨K,hK,h⟩ := jet_physical_prefixes sp reg
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with j hj
  intro G hG
  generalize he : cut (sp.P j) = N
  have hh := hj G hG
  simp only [he] at hh
  cases N with
  | zero =>
    have hz : edgeDifference ω (0:Seq) = 0 := by
      funext i
      simp [jet_edge_apply]
    simp only [jet_proj_zero,jet_axis_zero hw r,map_zero,flat,inverse,if_true,
      Bool.false_eq_true,if_false,solvePlus,solveMinus,neg_zero,hz,sub_zero,D]
    simp [jetA,jetC,mem_zero,size_zero]
  | succ n =>
    have ha : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
    have hu := hh.1 n 1 (Nat.lt_succ_self n) ha
    have h₁ := hh.2.1 n 1 (Nat.lt_succ_self n) ha
    have h₂ := hh.2.2 n 1 (Nat.lt_succ_self n) ha
    simpa only [jetU,jetV,jetPrefix_one,zero_div,D,map_sub] using And.intro hu (And.intro h₁ h₂)

end KAM.Supplement
