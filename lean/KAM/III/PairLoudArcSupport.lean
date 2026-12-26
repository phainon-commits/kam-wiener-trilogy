import KAM.III.PairLoudForcePhysicalExact
import KAM.III.PairLoudPlateauAll

noncomputable section
namespace KAM.III.History.LoudPhase
open Set Loud

theorem chartMask_inside {x : ℝ} (hx : chartMask x ≠ 0) :
    Int.fract x ∈ Ioo (0.2:ℝ) 0.7 := by
  constructor
  · by_contra! hn
    exact hx (interior_zero (a:=0.2) (b:=0.31) (c:=0.59) (d:=0.7) (by norm_num) (by norm_num) (.inl hn))
  · by_contra! hn
    exact hx (interior_zero (a:=0.2) (b:=0.31) (c:=0.59) (d:=0.7) (by norm_num) (by norm_num) (.inr hn))

theorem chartMask_one {x : ℝ} (hx : Int.fract x ∈ Icc (0.31:ℝ) 0.59) :
    chartMask x=1 := interior_one (by norm_num) (by norm_num) hx

theorem fastMask_one {x : ℝ} (hx : Int.fract x ∈ Icc (0.4:ℝ) 0.55) :
    fastMask x=1 := interior_one (by norm_num) (by norm_num) hx

theorem chartMask_bounds (x : ℝ) : chartMask x ∈ Icc (0:ℝ) 1 := interior_bounds ..
theorem fastMask_bounds (x : ℝ) : fastMask x ∈ Icc (0:ℝ) 1 := interior_bounds ..

theorem frac_perturbed {x y ε : ℝ} (h : |y-x| ≤ ε)
    (h₀ : ε ≤ Int.fract x) (h₁ : Int.fract x+ε < 1) :
    ⌊y⌋=⌊x⌋ ∧ Int.fract y=Int.fract x+(y-x) := by
  have hh := abs_le.mp h
  have hf : ⌊y⌋=⌊x⌋ := by
    apply Int.floor_eq_iff.mpr
    unfold Int.fract at h₀ h₁
    constructor <;> linarith only [hh.1,hh.2,h₀,h₁]
  exact ⟨hf,by unfold Int.fract; rw [hf]; ring⟩

theorem frac_chart_overlap {x y : ℝ} (h : |y-x| ≤ 0.006) (hx : chartMask x ≠ 0) :
    ⌊y⌋=⌊x⌋ ∧ Int.fract y ∈ Icc (0.194:ℝ) 0.706 := by
  have hx := chartMask_inside hx
  obtain ⟨hf,he⟩ := frac_perturbed h (by linarith only [hx.1]) (by linarith only [hx.2])
  rw [he]
  exact ⟨hf,⟨by linarith only [hx.1,(abs_le.mp h).1],by linarith only [hx.2,(abs_le.mp h).2]⟩⟩

theorem active_fast_interval {t f : ℝ} {n : ℤ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hf : |f| ≤ 0.005) (h : fastMask ((n:ℝ)+t+f) ≠ 0) :
    t ∈ Ioo (0.295:ℝ) 0.655 ∧ t+f ∈ Ioo (0.3:ℝ) 0.65 := by
  have hfr := fastMask_inside h
  have H := frac_perturbed (x:=((n:ℝ)+t+f)) (y:=((n:ℝ)+t)) (ε:=0.005)
    (by simpa only [show (n:ℝ)+t-((n:ℝ)+t+f)= -f by ring,abs_neg] using hf)
    (by linarith only [hfr.1]) (by linarith only [hfr.2])
  rw [show Int.fract ((n:ℝ)+t)=Int.fract t by rw [add_comm,Int.fract_add_intCast]] at H
  have ht' : t < 1 := by
    by_contra! h
    have hEq : t=1 := le_antisymm ht.2 h
    rw [hEq,Int.fract_one] at H
    rw [hEq] at hfr
    linarith only [H.2,hfr.1,(abs_le.mp hf).1,(abs_le.mp hf).2]
  rw [Int.fract_eq_self.mpr ⟨ht.1.le,ht'⟩] at H
  have hEq : Int.fract ((n:ℝ)+t+f)=t+f := by linarith only [H.2]
  rw [hEq] at hfr
  exact ⟨⟨by linarith only [hfr.1,(abs_le.mp hf).2],by linarith only [hfr.2,(abs_le.mp hf).1]⟩,hfr⟩

theorem frac_chart_plateau {x y : ℝ}
    (h : |y-x| ≤ 0.02) (hx : Int.fract x ∈ Icc (0.4:ℝ) 0.5) : chartMask y=1 := by
  have H := frac_perturbed h (by linarith only [hx.1]) (by linarith only [hx.2])
  apply chartMask_one
  rw [H.2]
  exact ⟨by linarith only [hx.1,(abs_le.mp h).1],by linarith only [hx.2,(abs_le.mp h).2]⟩

theorem frac_fast_plateau {x y : ℝ} (h : |y-x| ≤ 0.015) (hx : Int.fract x ∈ Icc (0.43:ℝ) 0.52) :
    fastMask y=1 := by
  have H := frac_perturbed h (by linarith only [hx.1]) (by linarith only [hx.2])
  apply fastMask_one
  rw [H.2]
  exact ⟨by linarith only [hx.1,(abs_le.mp h).1],by linarith only [hx.2,(abs_le.mp h).2]⟩

/-- The actual local coordinates and the integer used to choose their cell. -/
structure CellChartData (p : LiftParameters) (ell n : ℤ) (v : ℝ) where
  y : p.cells.cellD ell n v ∈ Icc (0.19:ℝ) 0.71
  theta : p.cells.θ ell ∈ Icc (0.19:ℝ) 0.71
  w : p.cells.θ ell+(p.cells.B:ℝ)/p.cells.D*p.cells.cellD ell n v ∈ Icc (0.19:ℝ) 0.71
  fast : (p.cells.U:ℝ)*v ∈ Icc (0.19:ℝ) 0.71
  cube : Int.fract (((n-p.cells.mp*ell:ℤ):ℝ)/p.cells.m) ∈ Icc (0.19:ℝ) 0.71

end KAM.III.History.LoudPhase
