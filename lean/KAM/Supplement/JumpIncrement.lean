import KAM.Supplement.WideJets

/-! A single real pair and either of the two strip costs. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


variable {hw : Irrational ω}

/-- The split cost is eventually at most the global type-two cost, uniformly in the pair. -/
theorem jetScale_global (h : ReadyPairs hw) :
    ∀ᶠ j in atTop, ∀ q : ℕ, jetScale (h.P j) (h.Q j) q ≤ (q:ℝ)^2 := by
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.2798)).comp
    h.p_top).eventually_ge_atTop 2] with j hj
  intro q
  unfold jetScale
  split
  · exact min_le_left _ _
  next hq =>
    let p : ℝ := h.P j
    have hp : 0 < p := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
    have he : 2 ≤ p^(0.2798:ℝ) := hj
    calc
      (h.Q j:ℝ) ≤ 2*p^(1.72:ℝ) := (h.Q_bounds j).2
      _ ≤ p^(0.2798:ℝ)*p^(1.72:ℝ) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = (p^(0.9999:ℝ))^2 := by
        rw [← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le]
        norm_num
      _ ≤ (q:ℝ)^2 := pow_le_pow_left₀ (by positivity) (le_of_not_ge hq) _

/-- Both the global choice and the piecewise cost use the same observation and constant. -/
def pairIncrement (ω : ℝ) (P Q : ℕ) (K : ℝ) (G : X) : Prop :=
  ∀ n : ℕ, n < cut P →
    let q := n+1
    let Y := axis ω r 0 (proj q G)-axis ω r 0 (proj n G) -
      flat ω (Jet.unpack r (proj q G-proj n G))
    Mem 0 Y ∧ ∀ M : ℝ, M = jetScale P Q q ∨ M = (q:ℝ)^2 →
      size 0 Y ≤ K*jetMass G q*(q:ℝ)*M^2*jetA ω G (cut P)

theorem pair_increment_ready (h : ReadyPairs hw) {C : ℝ} (reg : Shell.Regime ω 2 h.γ C r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖ ≤ rad (h.P j) →
      pairIncrement ω (h.P j) (h.Q j) K G := by
  obtain ⟨A,hA,hu⟩ := jet_uniform_crossoverR h reg
  obtain ⟨D₀,hD,hc⟩ := jet_refined_singleR h
  let C₁ := Real.exp (4*Real.pi)*(4960/(1/512:ℝ)+120)
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  let K := C₁*D₀^2*A
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hu,h.crossover_bracket,jetScale_global h,
    (tendsto_order.mp (jet_rad_tendstoR h)).2 _ (Shell.small_pos 2 reg.positive r)] with
    j hj hn hs ht
  intro G hg n hq
  let P := h.P j
  let Q := h.Q j
  let q := n+1
  have hqN : q ≤ cut P := hq
  have hqQ : (q:ℝ) ≤ 2*(Q:ℝ) :=
    (Nat.cast_le.mpr (hqN.trans ((Nat.sub_le _ _).trans hn.2))).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hb : jetGood q (jetU ω G) (1/128) (A*jetA ω G (cut P)) :=
    fun b z h₁ h₂ => (hj G hg).1 b z (h₁.trans_le hqN) h₂
  have he := jet_slice_errorR reg h (Nat.le_succ n) j hqQ (hg.trans ht.le) (hc j) hb
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton] at he
  refine ⟨he.1,?_⟩
  intro M hM
  have hm : jetScale P Q q ≤ M := by
    rcases hM with hM|hM
    · exact le_of_eq hM.symm
    · rw [hM]
      exact hs q
  refine he.2.trans ?_
  calc
    _ = K*jetMass G q*(q:ℝ)*jetScale P Q q^2*jetA ω G (cut P) := by
      dsimp [K,C₁,P,Q,q]
      ring
    _ ≤ _ := by
      have ha := jetMass_nonneg G q
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (jetScale_nonneg _ _ _) hm 2)
          (by positivity)) (jetA_nonneg _ _ _)

end KAM.Supplement
