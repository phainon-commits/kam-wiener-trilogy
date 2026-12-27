import KAM.Supplement.JetRates

/-! Weighted estimates are integrated by the true one-pair prefixes.
A diagonal operator on the response only multiplies its row derivatives. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

def jetEdgeMode (ω : ℝ) (j : ℤ) : ℂ := mode j * symbol ω j

theorem jetEdgeMode_apply (ω : ℝ) (u : Seq) :
    Coeff.diagonal (jetEdgeMode ω) u = D (edgeDifference ω u) := by
  funext i
  simp only [jetEdgeMode,Coeff.diagonal_apply,D,jet_edge_apply,mul_assoc]

theorem jetId_apply (u : Seq) : Coeff.diagonal (fun _ => (1:ℂ)) u = u := by
  funext i
  simp [Coeff.diagonal_apply]

theorem jet_diagonal_increment {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {G : X} (hG : ‖G‖ ≤ Shell.small τ C r)
    (n : ℕ) (m ref : Seq) {ρ B a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hcol : ∀ z ∈ Set.Icc (0:ℝ) 1,
      let Y := Coeff.diagonal m (Jet.unpack 0
        (column ω r 0 (jetPrefix G n z) (jetStep G n))) - ref
      Mem ρ Y ∧ size ρ Y ≤ B) :
    let Y := Coeff.diagonal m (axis ω r 0 (jetPrefix G n a) -
      axis ω r 0 (proj n G)) - (a:ℂ) • ref
    Mem ρ Y ∧ size ρ Y ≤ B*a := by
  let U := fun y : ℝ => Coeff.diagonal m (axis ω r 0 (jetPrefix G n y)) -
    (y:ℂ) • ref
  let V := fun y : ℝ => Coeff.diagonal m (Jet.unpack 0
    (column ω r 0 (jetPrefix G n y) (jetStep G n))) - ref
  have h := jet_forward_strip (u := U) (v := V) (t := a) ha.1
    (ρ := ρ) (B := B) (fun y hy i => ?_) (fun y hy => hcol y ⟨hy.1,hy.2.trans ha.2⟩)
  · have hEq : U a - U 0 = Coeff.diagonal m (axis ω r 0 (jetPrefix G n a) -
        axis ω r 0 (proj n G)) - (a:ℂ) • ref := by
      dsimp [U]
      simp only [zero_smul,sub_zero,jetPrefix_zero,map_sub,sub_right_comm]
    rwa [hEq] at h
  · have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans ha.2⟩
    have hfirst := (jetPrefix_column_row reg hw hG n hy' i).const_mul (m i)
    have hsecond := ((hasDerivAt_id y).ofReal_comp).mul_const (ref i)
    have hh := hfirst.sub hsecond
    change HasDerivAt (fun z => m i * axis ω r 0 (jetPrefix G n z) i - (z:ℂ) * ref i)
      (m i * Jet.unpack 0 (column ω r 0 (jetPrefix G n y) (jetStep G n)) i -
        ((1:ℝ):ℂ)*ref i) y at hh
    simpa only [U,V,Pi.sub_apply,Coeff.diagonal_apply,Pi.smul_apply,smul_eq_mul,
      Complex.ofReal_one,one_mul] using hh

theorem jet_diagonal_increment_bound {ω τ γ C : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {G : X} (hG : ‖G‖ ≤ Shell.small τ C r)
    (n : ℕ) (m : Seq) {ρ B a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hcol : ∀ z ∈ Set.Icc (0:ℝ) 1,
      let Y := Coeff.diagonal m (Jet.unpack 0
        (column ω r 0 (jetPrefix G n z) (jetStep G n)))
      Mem ρ Y ∧ size ρ Y ≤ B) :
    let Y := Coeff.diagonal m (axis ω r 0 (jetPrefix G n a) -
      axis ω r 0 (proj n G))
    Mem ρ Y ∧ size ρ Y ≤ B := by
  have h := jet_diagonal_increment reg hw hG n m 0 ha
    (fun z hz => by simpa only [sub_zero] using hcol z hz)
  dsimp only
  simp only [smul_zero,sub_zero] at h
  have hB : 0 ≤ B := (size_nonneg _ _).trans (hcol 0 ⟨le_rfl,by norm_num⟩).2
  exact ⟨h.1,h.2.trans (mul_le_of_le_one_right hB ha.2)⟩

end KAM.Supplement
