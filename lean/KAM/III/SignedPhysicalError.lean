import KAM.III.FlowFast
import KAM.III.SignedPhysicalReturns

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip

theorem PhysicalReturns.near {ω P : ℝ} {U : ℕ} {pU : ℤ} {z : Ledger.Point}
    (ret : PhysicalReturns ω P U pU z) (hz : Ledger.Domain z) (hP : 1 ≤ P)
    (hLarge : 16 ≤ P^(0.0001:ℝ)) {i j : ℕ}
    (hi : i < ⌊P^z.massExp⌋₊) (hj : j < ⌊P^z.massExp⌋₊) :
    Flow.Near U ω P (((ret.orbit.gridLabel U pU i-ret.orbit.gridLabel U pU j:ℤ):ℝ)/U) := by
  let d := ret.orbit.gridLabel U pU i-ret.orbit.gridLabel U pU j
  let θ := (d:ℝ)/(U:ℝ)
  have hθ : θ=(ret.orbit.gridLabel U pU i:ℝ)/U-(ret.orbit.gridLabel U pU j:ℝ)/U := by
    dsimp [θ,d]
    rw [Int.cast_sub,sub_div]
  have H := Ledger.signed_bounds hz
  have hp := zero_lt_one.trans_le hP
  have hW : 0.1205 ≤ z.widthExp := H.density.trans H.count_width
  have hθ₀ : |θ| ≤ 12*P^(-z.widthExp) := by
    refine (congrArg abs hθ).trans_le ((abs_sub _ _).trans ?_)
    linarith only [ret.centered i hi,ret.centered j hj]
  have hAbs {C a b : ℝ} (hC : C ≤ 16) (hAB : a+0.0001 ≤ b) :
      C*P^a ≤ P^b := by
    calc
      _ ≤ P^(0.0001:ℝ)*P^a := mul_le_mul_of_nonneg_right (hC.trans hLarge) (by positivity)
      _ = P^(0.0001+a) := (Real.rpow_add hp _ _).symm
      _ ≤ _ := pow_order hP (by linarith)
  refine ⟨⟨d,rfl⟩,hθ₀.trans (hAbs (by norm_num) (by linarith)),?_⟩
  refine ⟨ret.orbit.lag i-ret.orbit.lag j,-(ret.orbit.winding i-ret.orbit.winding j),?_,?_⟩
  · exact (ret.lag_pair i hi j hj).trans (hAbs (by norm_num) (by linarith [H.return_hi]))
  · rw [Int.cast_neg,← sub_eq_add_neg]
    change |θ-(((ret.orbit.lag i-ret.orbit.lag j:ℤ):ℝ)*ω-
      ((ret.orbit.winding i-ret.orbit.winding j:ℤ):ℝ))| ≤ _
    rw [hθ]
    exact (ret.angle i hi j hj).trans (hAbs (by norm_num) (by linarith [H.return_hi]))

def physicalCorrection (B : Strip.Seq) (L U X₀ τ s : ℝ) (i : ℤ) : ℝ :=
  let x := (i:ℝ)/U+X₀
  L*(value B (x+τ+s)-value B x)

theorem physical_return_error {ω P t L X₀ τ s : ℝ} {U : ℕ} {B : Strip.Seq}
    (phys : Flow.Physical U ω P t B) {d : ℤ} (near : Flow.Near U ω P ((d:ℝ)/U))
    (hL : 0 ≤ L) (hL' : L ≤ lStar P) (i : ℤ) :
    |physicalCorrection B L U X₀ τ s (i+d)-physicalCorrection B L U X₀ τ s i| ≤
      2*P^(-(0.06:ℝ)) := by
  let θ := (d:ℝ)/(U:ℝ)
  let x := (i:ℝ)/(U:ℝ)+X₀
  let y := x+τ+s
  have hθ : (((i+d:ℤ):ℝ)/(U:ℝ)+X₀)=x+θ := by dsimp [x,θ]; push_cast; ring
  have H₁ := phys.orbit θ near L hL hL' y
  have H₂ := phys.orbit θ near L hL hL' x
  unfold physicalCorrection
  dsimp only
  rw [hθ,show x+θ+τ+s=y+θ by dsimp [y]; ring]
  rw [show L*(value B (y+θ)-value B (x+θ))-L*(value B y-value B x)=
    L*((value B (y+θ)-value B y)-(value B (x+θ)-value B x)) by ring]
  rw [abs_mul,abs_of_nonneg hL]
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _) hL).trans (by rw [mul_add]; linarith)

theorem PhysicalReturns.physical_grid_error {ω P t L X₀ τ s : ℝ} {U : ℕ} {B : Strip.Seq}
    {pU : ℤ} {z : Ledger.Point} (ret : PhysicalReturns ω P U pU z)
    (phys : Flow.Physical U ω P t B) (hz : Ledger.Domain z) (hP : 1 ≤ P)
    (hLarge : 16 ≤ P^(0.0001:ℝ)) (hL : 0 ≤ L) (hL' : L ≤ lStar P)
    {i j : ℕ} (hi : i < ⌊P^z.massExp⌋₊) (hj : j < ⌊P^z.massExp⌋₊) (n : ℤ) :
    let d := ret.orbit.gridLabel U pU i-ret.orbit.gridLabel U pU j
    |physicalCorrection B L U X₀ τ s (n+d)-physicalCorrection B L U X₀ τ s n| ≤
      2*P^(-(0.06:ℝ)) :=
  physical_return_error phys (ret.near hz hP hLarge hi hj) hL hL' n

end KAM.III