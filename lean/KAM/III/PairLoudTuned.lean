import KAM.III.PairLoudRound
import KAM.III.PairLoudBlockIndices

noncomputable section
namespace KAM.III.History.LoudPhase

def kappa (d : CenterData) (θ σD : ℝ) : ℝ :=
  2*θ*d.D*(1-d.c*d.B)/(σD*d.U*d.ratio)

theorem kappa_bound (d : CenterData) {θ σD E : ℝ} (hE : 0 < E)
    (hθ : |θ| ≤ 1/(d.P:ℝ)) (hD : 1/(2*E) ≤ |σD|)
    (hcB : |1-d.c*d.B| ≤ 2) :
    |kappa d θ σD| ≤ 8*E*d.D/(d.U*d.M) := by
  have hP : 0 < (d.P:ℝ) := by exact_mod_cast d.Ppos
  have hU : 0 < (d.U:ℝ) := by exact_mod_cast d.Upos
  have hM : 0 < (d.M:ℝ) := by exact_mod_cast d.Mpos
  have hD' : 0 < (d.D:ℝ) := by exact_mod_cast d.Dpos
  have hσ : 0 < |σD| := (by positivity : 0 < 1/(2*E)).trans_le hD
  have hRat : 0 < d.ratio := div_pos hM hP
  unfold kappa
  rw [abs_div,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos hU,abs_of_pos hD',abs_of_pos hRat]
  have hn : 2 * |θ| *(d.D:ℝ) * |1-d.c*d.B| ≤ 2*(1/(d.P:ℝ))*d.D*2 :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ (by norm_num)) hD'.le)
      hcB (abs_nonneg _) (by positivity)
  calc
    _ ≤ (2*(1/(d.P:ℝ))*d.D*2)/(|σD| *d.U*d.ratio) := div_le_div_of_nonneg_right hn (by positivity)
    _ ≤ (2*(1/(d.P:ℝ))*d.D*2)/((1/(2*E))*d.U*d.ratio) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hU.le) hRat.le)
    _ = _ := by unfold CenterData.ratio; field_simp; ring

theorem height_choice (D V : ℝ) (hD : 0 < D) :
    ∃ d₀ : ℝ, |d₀| ≤ D^2 ∧ ∃ z : ℤ, d₀=V+(z:ℝ)*D^2 := by
  let z := ⌊V/D^2⌋
  refine ⟨V-(z:ℝ)*D^2,?_,-z,by push_cast; ring⟩
  have hlo := Int.floor_le (V/D^2)
  have hhi := Int.lt_floor_add_one (V/D^2)
  change (z:ℝ) ≤ V/D^2 at hlo
  change V/D^2 < (z:ℝ)+1 at hhi
  have hlo' := (le_div_iff₀ (by positivity : 0 < D^2)).mp hlo
  have hhi' := (div_lt_iff₀ (by positivity : 0 < D^2)).mp hhi
  rw [abs_of_nonneg (by linarith only [hlo'] : 0 ≤ V-(z:ℝ)*D^2)]
  nlinarith only [hhi']

theorem tuning_exists (d : CenterData) {κ k : ℝ} (hRatio : d.ratio < 1)
    (hκ : 0 < 1+κ) (hk : 0 < k)
    (hlarge : 10*(d.M:ℝ) ≤ Real.sqrt (2*k/
      (2*(d.U:ℝ)*d.m*(1+κ)/(3*(1-d.ratio)))))
    (hsmall : (d.P:ℝ) ≤ k/10) :
    ∃ K L : ℕ, ∃ t : Tuning, (d.M:ℤ) ∣ (K:ℤ) ∧ (d.P:ℤ) ∣ (L:ℤ) ∧
      t.U=d.U ∧ t.m=d.m ∧ t.L=L ∧ t.ratio=d.ratio ∧ t.κ=κ ∧ t.K₂=K ∧
      0<t.b ∧ k<(L:ℝ) ∧ (L:ℝ)<3*k ∧ |t.Lstar-t.L|≤(d.P:ℝ)/2 := by
  let A := 2*(d.U:ℝ)*d.m*(1+κ)/(3*(1-d.ratio))
  have hU : 0 < (d.U:ℝ) := by exact_mod_cast d.Upos
  have hm : 0 < (d.m:ℝ) := by exact_mod_cast d.mpos
  have hP : 0 < (d.P:ℝ) := by exact_mod_cast d.Ppos
  have hM : 0 < (d.M:ℝ) := by exact_mod_cast d.Mpos
  have hRat : 0 < d.ratio := div_pos hM hP
  have hA : 0 < A := by dsimp [A]; positivity
  have hM' : ((d.M.toNat:ℕ):ℝ)=d.M := by exact_mod_cast Int.toNat_of_nonneg d.Mpos.le
  have hP' : ((d.P.toNat:ℕ):ℝ)=d.P := by exact_mod_cast Int.toNat_of_nonneg d.Ppos.le
  obtain ⟨K,L,hK,hL,hKpos,hLlo,hLhi,herr⟩ := round_carrier
    (m:=d.M.toNat) (P:=d.P.toNat) (Nat.cast_pos.mp (by rwa [hM'])) (Nat.cast_pos.mp (by rwa [hP']))
    hA hk (by rwa [hM']) (by rwa [hP'])
  let t : Tuning := ⟨d.U,d.m,L,d.ratio,κ,K,hU,hm,hk.trans hLlo,hRat,hRatio,hκ⟩
  have hK0 : 0 < (K:ℝ) := Nat.cast_pos.mpr hKpos
  have hL0 : 0 < (L:ℝ) := hk.trans hLlo
  have hb : 0 < t.b := by
    change 0 < 2*(d.U:ℝ)^2*K/((L:ℝ)*(1-d.ratio))
    exact div_pos (by positivity) (mul_pos hL0 (sub_pos.mpr hRatio))
  have hS : t.Lstar = A*(K:ℝ)^2 := by unfold Tuning.Lstar; dsimp [t,A]; ring
  have hk₀ : (d.M:ℤ) ∣ (K:ℤ) := by
    rw [← Int.toNat_of_nonneg d.Mpos.le]
    exact_mod_cast hK
  have hl₀ : (d.P:ℤ) ∣ (L:ℤ) := by
    rw [← Int.toNat_of_nonneg d.Ppos.le]
    exact_mod_cast hL
  exact ⟨K,L,t,hk₀,hl₀,rfl,rfl,rfl,rfl,rfl,rfl,hb,hLlo,hLhi,by rwa [hS,show t.L=(L:ℝ) from rfl,← hP']⟩

end KAM.III.History.LoudPhase
