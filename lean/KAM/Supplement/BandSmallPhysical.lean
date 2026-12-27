import KAM.Supplement.BandLinear
import KAM.Supplement.BandPhase
import KAM.Supplement.JetSmall

/-! Compose the true-shell linearization with lattice projection and preserve
the exact observed support under conversion to radians. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III Filter
open Wiener (X proj)

theorem band_tail_support (G : X) {H N : ℕ} (hHN : H ≤ N) (ω : ℝ)
    {i : ℤ} (hi : N < i.natAbs) : flat ω (Jet.unpack r (proj N G-proj H G)) i = 0 := by
  apply norm_eq_zero.mp
  rw [flat_norm,band_tail_coeff,if_neg (not_le.mpr hi),if_neg (not_le.mpr (hHN.trans_lt hi))]
  simp

theorem band_tail_lattice_phase {ω : ℝ} {P H N s : ℕ} {L : ℝ}
    (hP : 0 < P) (hL : 0 < L) (hHN : H ≤ N) (G : X) (hs : lattice P s G) :
    ∃ p : Profile.Phase, sparse s p ∧ degree N p ∧
      Profile.phaseDisplacement P L p = Lattice.keep P (flat ω (Jet.unpack r (proj N G-proj H G))) := by
  let f := proj N G-proj H G
  let w := flat ω (Jet.unpack r f)
  have hR : RealSeq w := band_flat_real (Jet.unpack_real _ f).2 ω
  have h0 : w 0 = 0 := inverse_zero false ω _
  let p := bandPhase P N L w hR h0
  refine ⟨p,bandPhase_sparse L w hR h0 G hs ?_,bandPhase_degree P N L w hR h0,
    bandPhase_displacement hP hL w hR h0 ?_⟩
  · intro j _ hz
    apply norm_eq_zero.mp
    have hf : Jet.unpack r G ((j:ℤ)*(P:ℤ)) = 0 := by
      change G.val ((j:ℤ)*(P:ℤ)) / _ = _
      rw [hz,zero_div]
    change ‖flat ω (Jet.unpack r (proj N G-proj H G)) ((j:ℤ)*(P:ℤ))‖ = 0
    rw [flat_norm,band_tail_coeff,hf]
    simp
  · intro j hj
    apply band_tail_support G hHN ω
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact hj.trans_le (le_mul_of_one_le_right (Nat.zero_le _) hP)

theorem band_small_physical {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (s : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ (G : X) (L : ℕ),
      0 < L → ‖G‖ ≤ rad (sp.P j) → lattice (sp.P j) s G →
      jetA ω G (cut (sp.P j)) < (sp.P j:ℝ)^(-1.147:ℝ) →
      let P := sp.P j
      let Q := sp.Q j
      let H := ⌊(P:ℝ)^(0.8:ℝ)⌋₊
      ∃ p : Profile.Phase, sparse s p ∧ degree (cut P) p ∧
        let R := axis ω r 0 (proj (cut P) G) - axis ω r 0 (proj H G) - Profile.phaseDisplacement P L p
        Mem 0 R ∧ (Q:ℝ)*size 0 R ≤ K*(P:ℝ)^(-0.000599:ℝ) := by
  obtain ⟨K,hK,hSmall⟩ := jet_small_linear sp reg
  refine ⟨K+4,by positivity,?_⟩
  filter_upwards [hSmall,band_q_wide sp,Profile.crossover_bracket sp,
    (Flow.p_top sp).eventually (eventually_gt_atTop (1:ℝ))] with j hh hwδ hb hp₁
  intro G L hL hG hs hA
  let P := sp.P j
  let Q := sp.Q j
  let H := ⌊(P:ℝ)^(0.8:ℝ)⌋₊
  let N := cut P
  let w := flat ω (Jet.unpack r (proj N G-proj H G))
  let l := axis ω r 0 (proj N G)-axis ω r 0 (proj H G)
  have hp : 0 < P := SparsePairs.den_pos hw _
  have hpow : (P:ℝ)^(0.8:ℝ) < P := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hp₁
      (by norm_num : (0.8:ℝ) < 1)
  have hHP : H < P := Nat.cast_lt.mp ((Nat.floor_le (by positivity)).trans_lt hpow)
  have hHN : H ≤ N := by
    dsimp [N,cut,P] at *
    omega
  obtain ⟨p,hps,hpd,hpR⟩ := band_tail_lattice_phase (ω := ω) hp (Nat.cast_pos.mpr hL) hHN G hs
  have ha := hh G hG hHN hA.le
  have hf := band_linear_off sp j hwδ.1 hwδ.2.le G hG hHN
  have he : l-Profile.phaseDisplacement P L p = (l-w)+Lattice.drop P w := by
    rw [show Profile.phaseDisplacement P L p = Lattice.keep P w from hpR]
    calc
      _ = l-(Lattice.keep P w+Lattice.drop P w)+Lattice.drop P w := by abel
      _ = _ := by rw [Lattice.split]
  refine ⟨p,hps,hpd,?_⟩
  change Mem 0 (l-Profile.phaseDisplacement P L p) ∧
    (Q:ℝ)*size 0 (l-Profile.phaseDisplacement P L p) ≤ _
  rw [he]
  have hR := ha.1.add hf.1
  refine ⟨hR.1,(mul_le_mul_of_nonneg_left hR.2 (Nat.cast_nonneg Q)).trans ?_⟩
  rw [mul_add]
  have hlt : (P:ℝ)^(-0.292:ℝ) ≤ (P:ℝ)^(-0.000599:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp₁.le (by norm_num)
  have h₄ := hf.2.trans (mul_le_mul_of_nonneg_left hlt (by norm_num))
  exact (add_le_add ha.2 h₄).trans_eq (by ring)

end KAM.Supplement
