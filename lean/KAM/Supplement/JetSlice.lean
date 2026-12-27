import KAM.Supplement.JetTheorem

/-! Strip loss for adding only the Fourier pairs above a chosen cutoff. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III Filter
open Wiener (X proj)

theorem jet_slice_sum (u : ℕ → Seq) {H N : ℕ} (hHN : H ≤ N) {b : ℕ → ℝ}
    (h : ∀ n, H ≤ n → n < N → Mem 0 (u (n+1)-u n) ∧ size 0 (u (n+1)-u n) ≤ b n) :
    Mem 0 (u N-u H) ∧ size 0 (u N-u H) ≤ ∑ i ∈ Finset.Ico H N, b i := by
  induction N, hHN using Nat.le_induction with
  | base => simp [mem_zero,size_zero]
  | succ n hn ih =>
    have hRec := ih (fun i hi hii => h i hi (hii.trans (Nat.lt_succ_self n)))
    have hNext := h n hn (Nat.lt_succ_self n)
    have hAdd := hRec.1.add hNext.1
    rw [show u n-u H+(u (n+1)-u n)=u (n+1)-u H by abel] at hAdd
    rw [Finset.sum_Ico_succ_top hn]
    exact ⟨hAdd.1,hAdd.2.trans (add_le_add hRec.2 hNext.2)⟩

def jetFlatMode (ω : ℝ) (i : ℤ) : ℂ := -(jetPlusMode ω i*jetPlusMode (-ω) i)

theorem jet_flat_mode (ω : ℝ) (u : Seq) : Coeff.diagonal (jetFlatMode ω) u = flat ω u := by
  funext i
  simp only [jetFlatMode,jetPlusMode,flat,inverse,Bool.false_eq_true,if_false,if_true,
    solvePlus,solveMinus,Coeff.invertOffZero,Coeff.diagonal_apply,Pi.neg_apply]
  ring

theorem jet_slice_error {ω C : ℝ} (reg : Shell.Regime ω 2 1 C r)
    {hw : Irrational ω} (sp : SparsePairs hw) {N H : ℕ} (hHN : H ≤ N)
    (j : ℕ) (hNQ : (N:ℝ) ≤ 2*(sp.Q j:ℝ)) {G : X} (hG : ‖G‖ ≤ Shell.small 2 C r)
    {K B : ℝ} (hCost : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ 2*(sp.Q j:ℝ) →
      SingleCost ω ((1/512:ℝ)/(L:ℝ)) (K*jetScale (sp.P j) (sp.Q j) L))
    (hU : jetGood N (jetU ω G) (1/128) B) :
    let u := axis ω r 0 (proj N G)-axis ω r 0 (proj H G) -
      flat ω (Jet.unpack r (proj N G-proj H G))
    let C₁ := Real.exp (4*Real.pi)*(4960/(1/512:ℝ)+120)
    Mem 0 u ∧ size 0 u ≤
      ∑ n ∈ Finset.Ico H N, C₁*(K*jetScale (sp.P j) (sp.Q j) (n+1))^2*
        jetMass G (n+1)*((n+1:ℕ):ℝ)*B := by
  let u n := jetFamily ω G (fun _ => 1)
    (fun f => Coeff.diagonal (jetFlatMode ω) (Jet.unpack r f)) n 0
  let C₁ := Real.exp (4*Real.pi)*(4960/(1/512:ℝ)+120)
  have hStep (n : ℕ) (hn : n < N) :
      Mem 0 (u (n+1)-u n) ∧ size 0 (u (n+1)-u n) ≤
        C₁*(K*jetScale (sp.P j) (sp.Q j) (n+1))^2*jetMass G (n+1)*((n+1:ℕ):ℝ)*B := by
    have hq : ((n+1:ℕ):ℝ) ≤ 2*(sp.Q j:ℝ) := (Nat.cast_le.mpr (Nat.succ_le_of_lt hn)).trans hNQ
    have hc := @hCost (n+1) (Nat.succ_pos n) hq
    have h := jet_diagonal_increment reg hw hG n (fun _ => 1) (flat ω (Jet.unpack r (jetStep G n)))
      (ρ := 0) (a := 1) (B := C₁*(K*jetScale (sp.P j) (sp.Q j) (n+1))^2*
        jetMass G (n+1)*((n+1:ℕ):ℝ)*B) ⟨by norm_num,le_rfl⟩ (fun a ha => ?_)
    · simp only [u,jetFamily,jetId_apply,jetPrefix_zero,jetPrefix_one,jet_flat_mode] at h ⊢
      rw [← jet_flat_mode,← jet_flat_mode,sub_sub_sub_comm,← map_sub,← map_sub,← jetStep,
        jet_flat_mode]
      simpa only [Complex.ofReal_one,one_smul,mul_one] using h
    · have h := (jet_scaled_displacement reg hw hG n ha (β := 0) le_rfl (by norm_num)
          (by norm_num [jetWidth]) (show SingleCost ω (((1/128:ℝ)-0)/4/((n+1:ℕ):ℝ))
            (K*jetScale (sp.P j) (sp.Q j) (n+1)) by
              rw [show ((1/128:ℝ)-0)/4=1/512 by norm_num]; exact @hc)
          (hU n a hn ha).1 (hU n a hn ha).2).1
      simpa only [jetId_apply,zero_div,C₁,show ((1/128:ℝ)-0)/4=1/512 by norm_num] using h
  have h := jet_slice_sum u hHN (fun n _ hn => hStep n hn)
  have hu : u N-u H = axis ω r 0 (proj N G)-axis ω r 0 (proj H G) -
      flat ω (Jet.unpack r (proj N G-proj H G)) := by
    simp only [u,jetFamily,jetPrefix_zero,jetId_apply,sub_sub_sub_comm,map_sub,jet_flat_mode]
    rw [← jet_flat_mode,← jet_flat_mode,← map_sub,jet_flat_mode]
  rwa [hu] at h

end KAM.Supplement
