import KAM.III.PairCubicGeometry
import Mathlib.Algebra.Order.Floor.Ring

/-! Exact centers in the active cells of the four-lift construction. -/
noncomputable section
namespace KAM.III.History.LoudPhase

structure CenterData where
  B : ℤ
  D : ℤ
  E : ℤ
  U : ℤ
  V : ℤ
  m : ℤ
  mp : ℤ
  h : ℤ
  hp : ℤ
  H : ℤ
  e : ℤ
  sigma : ℤ
  Dpos : 0 < D
  Upos : 0 < U
  mpos : 0 < m
  Vpos : 0 < V
  Hnn : 0 ≤ H
  predecessor : E = e*D+B
  current : U = m*E+mp*D
  previous : V = h*E+hp*D
  determinant : m*hp-h*mp=sigma
  unit : sigma^2=1

namespace CenterData

variable (d : CenterData)

def M := d.V+d.H*d.U
def P := d.U^2+d.V
def a := d.H*d.m+d.h
def c : ℝ := (d.a:ℝ)/d.M
def ratio : ℝ := (d.M:ℝ)/d.P
def residue (ell : ℤ) : ℤ := (d.B*ell)%d.D
def θ (ell : ℤ) : ℝ := (d.residue ell:ℝ)/d.D
def A (ell : ℤ) : ℝ := (ell:ℝ)/d.D-d.c*d.θ ell
def center (ell : ℤ) : ℤ := d.m*((d.E*ell)/d.D)+d.mp*ell

theorem Mpos : 0 < d.M := add_pos_of_pos_of_nonneg d.Vpos (mul_nonneg d.Hnn d.Upos.le)
theorem Ppos : 0 < d.P := add_pos_of_nonneg_of_pos (sq_nonneg d.U) d.Vpos

theorem residue_predecessor (ell : ℤ) :
    d.E*ell = ((d.E*ell)/d.D)*d.D+d.residue ell := by
  have he : (d.E*ell)%d.D = d.residue ell := by
    unfold residue
    rw [d.predecessor,add_mul,Int.add_emod]
    have hh : d.e*d.D*ell = (d.e*ell)*d.D := by ring
    rw [hh,Int.mul_emod_left,zero_add,Int.emod_emod]
  rw [← he]
  have hh := Int.emod_add_mul_ediv (d.E*ell) d.D
  linarith only [hh,show d.D*((d.E*ell)/d.D)=((d.E*ell)/d.D)*d.D by ring]

theorem center_relation (ell : ℤ) :
    d.U*ell = d.center ell*d.D+d.m*d.residue ell := by
  unfold center
  rw [d.current]
  calc
    (d.m*d.E+d.mp*d.D)*ell = d.m*(d.E*ell)+d.mp*ell*d.D := by ring
    _ = _ := by linear_combination d.m*(d.residue_predecessor ell)

theorem M_relation : d.m*d.M-d.a*d.U=d.sigma*d.D := by
  unfold M a
  rw [d.current,d.previous,← d.determinant]
  ring

theorem M_center_integral (ell : ℤ) :
    (d.M:ℝ)*d.A ell =
      ((d.a*((d.E*ell)/d.D)+(d.H*d.mp+d.hp)*ell : ℤ):ℝ) := by
  have hD : (d.D:ℝ) ≠ 0 := by exact_mod_cast d.Dpos.ne'
  have hM : (d.M:ℝ) ≠ 0 := by exact_mod_cast d.Mpos.ne'
  have hME : d.M=d.a*d.E+(d.H*d.mp+d.hp)*d.D := by
    unfold M a
    rw [d.current,d.previous]
    ring
  have hI := congrArg (fun z : ℤ => (z:ℝ)) (d.residue_predecessor ell)
  push_cast at hI
  unfold A c θ
  push_cast
  field_simp
  have he : (d.M:ℝ) = (d.a:ℝ)*d.E+(↑d.H*↑d.mp+↑d.hp)*↑d.D := by exact_mod_cast hME
  rw [he]
  linear_combination (d.a:ℝ)*hI

theorem exact_center_gap (ell : ℤ) :
    (d.U:ℝ)*d.A ell-d.center ell = (d.sigma:ℝ)*d.D*d.θ ell/d.M := by
  have hD : (d.D:ℝ) ≠ 0 := by exact_mod_cast d.Dpos.ne'
  have hM : (d.M:ℝ) ≠ 0 := by exact_mod_cast d.Mpos.ne'
  have hC := congrArg (fun z : ℤ => (z:ℝ)) (d.center_relation ell)
  have hM' := congrArg (fun z : ℤ => (z:ℝ)) d.M_relation
  push_cast at hC hM'
  unfold A c θ
  field_simp
  linear_combination (d.M:ℝ)*hC + (d.residue ell:ℝ)*hM'

def X (ell n : ℤ) : ℝ := (n:ℝ)/d.U-d.A ell
def X₀ (ell n : ℤ) : ℝ := ((n-d.center ell : ℤ):ℝ)/d.U
def common (ell n : ℤ) (u : ℝ) : ℝ := d.U*u+d.ratio*d.U*d.X ell n

theorem shift_integral (hP : d.U ∣ d.P-d.M) (ell n : ℤ) (u : ℝ) :
    ∃ j : ℤ, (d.P:ℝ)*((n:ℝ)/d.U+u-d.common ell n u/d.U)=j := by
  obtain ⟨q,hq⟩ := hP
  refine ⟨q*n+d.a*((d.E*ell)/d.D)+(d.H*d.mp+d.hp)*ell,?_⟩
  have hU : (d.U:ℝ) ≠ 0 := by exact_mod_cast d.Upos.ne'
  have hP' : (d.P:ℝ) ≠ 0 := by exact_mod_cast d.Ppos.ne'
  have hq' := congrArg (fun z : ℤ => (z:ℝ)) hq
  have hC := d.M_center_integral ell
  push_cast at hq' hC ⊢
  calc
    _ = ((d.P:ℝ)-d.M)*n/d.U+d.M*d.A ell := by
      unfold common ratio X
      field_simp; ring
    _ = _ := by rw [hq',hC]; field_simp; ring

theorem divisible_shift : d.U ∣ d.P-d.M := by
  refine ⟨d.U-d.H,?_⟩
  unfold P M
  ring

theorem quadratic_integer (ell n K : ℤ) (hK : d.M ∣ K) :
    ∃ j : ℤ, (K:ℝ)*((n:ℝ)-d.U*d.A ell)^2 -
      (K:ℝ)*(d.D:ℝ)^2*(d.θ ell)^2/(d.M:ℝ)^2=j := by
  obtain ⟨v,hv⟩ := hK
  refine ⟨K*(n-d.center ell)^2 - 2*v*(n-d.center ell)*d.sigma*d.residue ell,?_⟩
  have hD : (d.D:ℝ) ≠ 0 := by exact_mod_cast d.Dpos.ne'
  have hM : (d.M:ℝ) ≠ 0 := by exact_mod_cast d.Mpos.ne'
  have hC := d.exact_center_gap ell
  have hV := congrArg (fun z : ℤ => (z:ℝ)) hv
  have hS := congrArg (fun z : ℤ => (z:ℝ)) d.unit
  push_cast at hV hS ⊢
  have hh : (d.U:ℝ)*d.A ell = d.center ell+(d.sigma:ℝ)*(d.residue ell:ℝ)/d.M := by
    have h := (show (d.D:ℝ)*d.θ ell=d.residue ell by unfold θ; field_simp)
    rw [mul_assoc,h] at hC
    linarith only [hC]
  have hT : (d.D:ℝ)^2*(d.θ ell)^2=(d.residue ell:ℝ)^2 := by
    unfold θ
    field_simp
  rw [hh,mul_assoc (K:ℝ),hT]
  calc
    _ = (K:ℝ)*((n:ℝ)-d.center ell)^2 -
      2*((K:ℝ)/d.M)*((n:ℝ)-d.center ell)*d.sigma*d.residue ell := by
      field_simp
      linear_combination (K:ℝ)*(d.residue ell:ℝ)^2*hS
    _ = _ := by rw [hV]; field_simp

end CenterData

theorem mixed_square (y θ B D c : ℝ) (hB : B ≠ 0) (hD : D ≠ 0) :
    (y/D+c*θ)^2 = (1-c*B)*(y/D)^2+(c/B)*(θ+B*y/D)^2+(c^2-c/B)*θ^2 := by
  field_simp
  ring

theorem cube_residue (m x y : ℤ) (hxy : m ∣ x-y) : m ∣ x^3-y^3 := by
  obtain ⟨q,hq⟩ := hxy
  refine ⟨q*(x^2+x*y+y^2),?_⟩
  linear_combination (x^2+x*y+y^2)*hq

end KAM.III.History.LoudPhase
