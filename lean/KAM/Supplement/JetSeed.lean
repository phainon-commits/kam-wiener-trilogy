import KAM.Supplement.JetAggregate

/-! The coarse seed for width contraction, using the actual column on an
outer strip. Its factor is polynomial in the cutoff. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

theorem jet_chord_le (ω : ℝ) (i : ℤ) : chord ω i ≤ 2 := by
  rw [chord_eq]
  linarith [Real.sin_le_one (Real.pi * err ω i)]

theorem jet_edge_size {ρ ω : ℝ} {v : Seq} (hv : Mem ρ v) :
    Mem ρ (edgeDifference ω v) ∧ size ρ (edgeDifference ω v) ≤ 2 * size ρ v := by
  have he : edgeDifference ω v = Coeff.diagonal (symbol ω) v := by
    funext i
    rw [jet_edge_apply,Coeff.diagonal_apply]
  rw [he]
  apply hv.diagonal
  intro i
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (jet_chord_le ω i) (weight_pos _ _).le

theorem jet_mass_le_ATerm {ω : ℝ} (hw : Irrational ω) (G : X) (n : ℕ) :
    jetMass G (n+1) ≤ 4*jetATerm ω G n := by
  have hc := chord_pos hw (by positivity : ((n+1:ℕ):ℤ) ≠ 0)
  have hc' : (1:ℝ)/2 ≤ (chord ω (n+1:ℕ))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hc]
    simpa using jet_chord_le ω (n+1:ℕ)
  have h := pow_le_pow_left₀ (by norm_num) hc' 2
  unfold jetATerm
  nlinarith only [mul_le_mul_of_nonneg_left h (jetMass_nonneg G (n+1))]

theorem jet_mass_le_CTerm {ω : ℝ} (hw : Irrational ω) (G : X) (n : ℕ) :
    ((n+1:ℕ):ℝ)*jetMass G (n+1) ≤ 2*jetCTerm ω G n := by
  have hc := chord_pos hw (by positivity : ((n+1:ℕ):ℤ) ≠ 0)
  have hc' : (1:ℝ)/2 ≤ (chord ω (n+1:ℕ))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hc]
    simpa using jet_chord_le ω (n+1:ℕ)
  unfold jetCTerm
  rw [Nat.cast_add,Nat.cast_one]
  nlinarith only [mul_le_mul_of_nonneg_left hc' (show 0 ≤ ((n:ℝ)+1)*jetMass G (n+1) from
    mul_nonneg (by positivity) (jetMass_nonneg G (n+1)))]

def jetSeedConstant (K : ℝ) : ℝ := 245760 * K^2 * Real.exp (4*Real.pi)

theorem jet_seed_column {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {G : X} (hG : ‖G‖ ≤ Shell.small τ C r)
    (n : ℕ) {a K : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hc : SingleCost ω ((1/512:ℝ)/((n+1:ℕ):ℝ)) (K*((n+1:ℕ):ℝ)^2)) :
    let q := ((n+1:ℕ):ℝ)
    let Y := Jet.unpack 0 (column ω r 0 (jetPrefix G n a) (jetStep G n))
    (Mem (jetWidth/q) Y ∧ size (jetWidth/q) Y ≤ jetSeedConstant K*q^4*jetATerm ω G n) ∧
      (Mem (jetWidth/q) (D (edgeDifference ω Y)) ∧
        size (jetWidth/q) (D (edgeDifference ω Y)) ≤ jetSeedConstant K*q^4*jetCTerm ω G n) := by
  let q := ((n+1:ℕ):ℝ)
  let ρ := (1/32:ℝ)/q
  let σ := (1/512:ℝ)/q
  let J := K*q^2
  let f := jetPrefix G n a
  let H := jetStep G n
  let F := Jet.unpack r H
  let M := size (2/q) F
  let Y := Jet.unpack 0 (column ω r 0 f H)
  have hq : 0 < q := by dsimp [q]; positivity
  have hs : 0 < σ := by positivity
  have hp : 0 < ρ := by positivity
  have hρ : 2*σ < ρ := by
    dsimp [σ,ρ]
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by norm_num) hq
  have hq₁ : 1 ≤ q := Nat.one_le_cast.mpr (Nat.succ_pos n)
  have hρ1 : ρ ≤ 1 := by
    apply (div_le_iff₀ hq).mpr
    rw [one_mul]
    exact (show (1/32:ℝ) ≤ 1 by norm_num).trans hq₁
  have hf : ‖f‖ ≤ Shell.small τ C r := (jetPrefix_norm G n ha).trans hG
  obtain ⟨b,hb,hId⟩ := jet_column_data reg hw (Nat.succ_pos n) hf
    (jetPrefix_proj G n a) (jetStep_proj G n) hp le_rfl
  have hpair := response_pair hb.slopePair hb.reciprocalPair hb.reciprocalZero
    (by rw [unit_at_zero,norm_one]; norm_num) hb.sourcePair reg.dio reg.tau reg.gamma hs hρ hρ1 hc
  rw [← hId] at hpair
  have hR : jetWidth/q ≤ ρ-σ-σ-σ := by
    dsimp [jetWidth,ρ,σ]
    rw [← sub_div,← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right (by norm_num) hq.le
  have hR' : jetWidth/q ≤ ρ-σ-σ := hR.trans (sub_le_self _ hs.le)
  have hM : M = Real.exp (4*Real.pi)*jetMass G (n+1) := jetStep_source G n
  have hY : size (ρ-σ-σ) Y ≤ 120*J^2*M := hpair.fst
  have hV := jet_edge_size (ω:=ω) hpair.left
  have hD := hV.1.derivative hs
  refine ⟨⟨(hpair.left.restrict hR').1,?_⟩,(hD.1.restrict hR).1,?_⟩
  · refine ((hpair.left.restrict hR').2.trans hY).trans ?_
    rw [hM]
    unfold jetSeedConstant
    dsimp [J]
    have ht := mul_le_mul_of_nonneg_left (jet_mass_le_ATerm hw G n)
      (show 0 ≤ 120*(K*q^2)^2*Real.exp (4*Real.pi) by positivity)
    have hc' : 0 ≤ K^2*Real.exp (4*Real.pi)*q^4*jetATerm ω G n := by
      exact mul_nonneg (by positivity) (jetATerm_nonneg _ _ _)
    nlinarith only [ht,hc']
  · refine (hD.1.restrict hR).2.trans (hD.2.trans ?_)
    refine (mul_le_mul_of_nonneg_left (hV.2.trans
      (mul_le_mul_of_nonneg_left hY (by norm_num))) (inv_nonneg.mpr hs.le)).trans ?_
    rw [hM]
    unfold jetSeedConstant
    dsimp [σ,J]
    rw [inv_div]
    have ht := mul_le_mul_of_nonneg_left (jet_mass_le_CTerm hw G n)
      (show 0 ≤ 122880*K^2*Real.exp (4*Real.pi)*q^4 by positivity)
    nlinarith only [ht]

def jetU (ω : ℝ) (G : X) (n : ℕ) (a : ℝ) : Seq := axis ω r 0 (jetPrefix G n a)

def jetV (ω : ℝ) (G : X) (n : ℕ) (a : ℝ) : Seq := D (edgeDifference ω (jetU ω G n a))

theorem jet_seed {ω τ γ C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω τ γ C r) :
    ∃ K : ℝ, 0 < K ∧ ∀ (G : X) (N : ℕ), ‖G‖ ≤ Shell.small τ C r →
      jetGood N (jetU ω G) jetWidth (K*(N:ℝ)^4*jetA ω G N) ∧
        jetGood N (jetV ω G) jetWidth (K*(N:ℝ)^4*jetC ω G N) := by
  obtain ⟨K,hK,hCost⟩ := jet_global_single sp (c := 1/512) (by norm_num)
  refine ⟨jetSeedConstant K,by unfold jetSeedConstant; positivity,?_⟩
  intro G N hG
  have hcw : 0 ≤ jetWidth := by norm_num [jetWidth]
  have hA (n : ℕ) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :=
    (jet_seed_column reg hw hG n ha (hCost (n+1) (Nat.succ_pos n))).1
  have hC (n : ℕ) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :=
    (jet_seed_column reg hw hG n ha (hCost (n+1) (Nat.succ_pos n))).2
  have hK0 : 0 ≤ jetSeedConstant K := by unfold jetSeedConstant; positivity
  have hQ (n : ℕ) (hn : n < N) : (((n+1:ℕ):ℝ)^4) ≤ (N:ℝ)^4 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.succ_le_of_lt hn)) _
  have hA' := jet_aggregate reg hw hG (N := N) (fun _ => 1) (fun _ => 0) hcw
    (b := fun i => jetSeedConstant K*(N:ℝ)^4*jetATerm ω G i)
    (fun i _ => mul_nonneg (mul_nonneg hK0 (by positivity)) (jetATerm_nonneg _ _ _)) rfl
    (by intro _ _; simp) (fun n hn a ha => ?_)
  · have hC' := jet_aggregate reg hw hG (N := N) (jetEdgeMode ω) (fun _ => 0) hcw
      (b := fun i => jetSeedConstant K*(N:ℝ)^4*jetCTerm ω G i)
      (fun i _ => mul_nonneg (mul_nonneg hK0 (by positivity)) (jetCTerm_nonneg _ _ _)) rfl
      (by intro _ _; simp) (fun n hn a ha => ?_)
    · unfold jetGood jetFamily at hA' hC'
      simp only [jetId_apply,jetEdgeMode_apply,sub_zero,← Finset.mul_sum] at hA' hC'
      exact ⟨hA',hC'⟩
    · simp only [jetEdgeMode_apply,sub_zero]
      exact ⟨(hC n a ha).1,(hC n a ha).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hQ n hn) hK0) (jetCTerm_nonneg _ _ _))⟩
  · simp only [jetId_apply,sub_zero]
    exact ⟨(hA n a ha).1,(hA n a ha).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hQ n hn) hK0) (jetATerm_nonneg _ _ _))⟩

end KAM.Supplement
