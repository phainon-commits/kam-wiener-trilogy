import KAM.III.PairLoudAlongPath
import KAM.III.PairLoudActiveGeometry

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter Set

structure CellIndex {ω : ℝ} (hw : Irrational ω) (A : ℝ) where
  index : ProfileIndex hw A
  n : ℤ

namespace CellIndex
variable {ω A : ℝ} {hw : Irrational ω}

abbrev p (c : CellIndex hw A) := c.index.p
abbrev u (c : CellIndex hw A) := c.index.u
def ell (c : CellIndex hw A) : ℤ := ⌊(c.p.cells.D:ℝ)*c.n/c.p.cells.U⌋
def lfilter (hw : Irrational ω) (A : ℝ) : Filter (CellIndex hw A) := comap index (ProfileIndex.scales hw A)
abbrev Powers (f : CellIndex hw A → ℝ) (w : ℝ) := ScalarPower (lfilter hw A) u f w
abbrev Jets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : CellIndex hw A → E → F) (w : ℝ) :=
  ProfilePower (lfilter hw A) u f w

theorem map_index : Tendsto (index : CellIndex hw A → ProfileIndex hw A)
    (lfilter hw A) (ProfileIndex.scales hw A) := map_comap_le

theorem grow : Tendsto (u : CellIndex hw A → ℝ) (lfilter hw A) atTop :=
  ProfileIndex.grow.comp map_index

theorem pos : ∀ᶠ c : CellIndex hw A in lfilter hw A, 0 < c.u := map_index.eventually ProfileIndex.pos
theorem large : ∀ᶠ c : CellIndex hw A in lfilter hw A, 1 ≤ c.u := map_index.eventually ProfileIndex.large

theorem pull_scalar {f : ProfileIndex hw A → ℝ} {a : ℝ} (h : ProfileIndex.Scalar f a) :
    Powers (fun c => f c.index) a := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,map_index.eventually h⟩

theorem pull_jets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ProfileIndex hw A → E → F} {a : ℝ}
    (h : ProfileIndex.Jets f a) : Jets (fun c => f c.index) a := by
  intro n
  obtain ⟨B,hB,h⟩ := h n
  exact ⟨B,hB,map_index.eventually h⟩

def X (c : CellIndex hw A) : ℝ := c.p.cells.X c.ell c.n
def X₀ (c : CellIndex hw A) : ℝ := c.p.cells.X₀ c.ell c.n
def θ (c : CellIndex hw A) : ℝ := c.p.cells.θ c.ell
def Drow (c : CellIndex hw A) : ℝ := Int.fract ((c.p.cells.D:ℝ)*c.n/c.p.cells.U)
def xShift (c : CellIndex hw A) : ℝ := c.p.tune.ratio*c.u*c.X
def centerW (c : CellIndex hw A) : ℝ := (c.p.cells.m:ℝ)/c.u*c.θ

theorem zero_cell (c : CellIndex hw A) : c.p.cells.cellD c.ell c.n 0=c.Drow := by
  unfold CenterData.cellD CenterData.cellLift Drow ell Int.fract
  ring

theorem X_actual (c : CellIndex hw A) : c.X=c.Drow/c.p.cells.D+c.p.cells.c*c.θ := by
  have H := c.p.cells.cellX c.ell c.n 0
  rw [c.zero_cell,add_zero] at H
  exact H.symm

theorem X₀_actual (c : CellIndex hw A) : c.X₀=c.Drow/c.p.cells.D+c.centerW := by
  have H := c.p.cells.cellX₀ c.ell c.n 0
  rw [c.zero_cell,add_zero] at H
  have hU : (c.p.cells.U:ℝ)=c.u := by rw [c.index.lift.center]; rfl
  rw [hU] at H
  exact H.symm

theorem X_gap (c : CellIndex hw A) :
    c.X₀-c.X=(c.p.cells.sigma:ℝ)*(c.p.cells.D:ℝ)*c.θ/(c.u*c.p.cells.M) := by
  have H := c.p.cells.exact_center_gap c.ell
  have hU : (c.p.cells.U:ℝ)=c.u := by rw [c.index.lift.center]; rfl
  have hU' : (c.p.cells.U:ℝ) ≠ 0 := by exact_mod_cast c.p.cells.Upos.ne'
  have hM : (c.p.cells.M:ℝ) ≠ 0 := by exact_mod_cast c.p.cells.Mpos.ne'
  rw [← hU]
  unfold X X₀ CenterData.X CenterData.X₀ θ
  push_cast
  field_simp
  rw [eq_div_iff hM] at H
  linear_combination H

theorem scalar_compact (f : CellIndex hw A → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c, |f c| ≤ B) : Powers f 0 :=
  ⟨B,hB,Eventually.of_forall fun c => by simpa only [Real.rpow_zero,mul_one] using h c⟩

theorem scalar_add {f g : CellIndex hw A → ℝ} {a : ℝ}
    (hf : Powers f a) (hg : Powers g a) : Powers (fun c => f c+g c) a := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,g⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,g] with i hi hg
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add hi hg)

theorem θ_power : Powers (θ : CellIndex hw A → ℝ) 0 := scalar_compact θ zero_le_one fun c =>
  (abs_of_nonneg (c.p.cells.θ_range c.ell).1).trans_le (c.p.cells.θ_range c.ell).2.le

theorem Drow_power : Powers (Drow : CellIndex hw A → ℝ) 0 := scalar_compact Drow zero_le_one
  (fun c => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one ((c.p.cells.D:ℝ)*c.n/c.p.cells.U)).le)

theorem centerW_power : Powers (centerW : CellIndex hw A → ℝ) (mu-1) := by
  have H := ((pull_scalar (ProfileIndex.m_power (hw:=hw) (A:=A))).mul pos (pull_scalar ProfileIndex.inv_U_pow)).mul pos θ_power
  change Powers (fun c : CellIndex hw A => (c.p.cells.m:ℝ)/c.u*c.θ) (mu-1)
  simpa only [div_eq_mul_inv,sub_eq_add_neg,add_zero] using H

theorem Drow_scaled :
    Powers (fun c : CellIndex hw A => c.Drow/c.p.cells.D) (-dExponent) := by
  have hD := (Drow_power (hw:=hw) (A:=A)).mul pos (pull_scalar ProfileIndex.inverse_D_power)
  simpa only [div_eq_mul_inv,zero_add] using hD

theorem X_power (hA : 1 ≤ A) : Powers (X : CellIndex hw A → ℝ) (-dExponent) := by
  have hc := (pull_scalar (ProfileIndex.scalar_c (hw:=hw) hA)).mul pos θ_power
  have hc' := hc.weaken large (show -e+0≤ -dExponent by norm_num [e,mu,dExponent])
  rw [show (X : CellIndex hw A → ℝ) = (fun c => c.Drow/(c.p.cells.D:ℝ)+c.p.cells.c*c.θ)
    from funext X_actual]
  exact scalar_add Drow_scaled hc'

theorem X₀_power : Powers (X₀ : CellIndex hw A → ℝ) (-dExponent) := by
  rw [show (X₀ : CellIndex hw A → ℝ) = (fun c => c.Drow/(c.p.cells.D:ℝ)+c.centerW)
    from funext X₀_actual]
  exact scalar_add Drow_scaled (centerW_power.weaken large (by norm_num [mu,dExponent]))

theorem ratio_power (hA : 1 ≤ A) :
    Powers (fun c : CellIndex hw A => c.p.tune.ratio) (χ-1) := by
  have hA₀ := zero_lt_one.trans_le hA
  refine ⟨3*A,by positivity,Eventually.of_forall fun c => ?_⟩
  rw [abs_of_pos c.p.tune.Ratiopos,c.p.alignRatio,c.index.lift.center]
  exact ((blocks c.index.j).center_basic_bounds c.index.loud A hA).2.1

theorem xShift_power (hA : 1 ≤ A) : Powers (xShift : CellIndex hw A → ℝ) (χ-dExponent) := by
  have H := ((ratio_power (hw:=hw) hA).mul pos (pull_scalar ProfileIndex.U_pow)).mul pos (X_power hA)
  rw [show χ-1+1+ -dExponent = χ-dExponent by ring] at H
  exact H

end CellIndex
end KAM.III.History.LoudPhase
