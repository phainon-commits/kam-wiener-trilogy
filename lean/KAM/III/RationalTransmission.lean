import KAM.III.FlowFast
import KAM.III.RationalChordGeometry

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.III.Lattice KAM.III.Moment Set

namespace Flow.Transmission
variable {P : ℝ} {U : ℕ} {J : Strip.Seq}
variable (tr : Flow.Transmission U P J)
include tr

theorem shiftZ (x z w : ℝ) :
    |torus U J x w-torus U J x z| ≤ P^(-(1.30:ℝ))*|w-z| := by
  exact rational_lipschitz_of_deriv (tr.dz x)
    (fun t => torus_bound tr.fast_mem U x t) z w

theorem lag_difference (hU : 0 < U) (n : ℤ) (ν : ℕ) (x s : ℝ) :
    let y := (n:ℝ)/(U:ℝ)+x
    let τ := (ν:ℝ)/(U:ℝ)
    |value J (y+τ+s)-value J y| ≤
      P^(-(1.28:ℝ))*|τ+s|+P^(-(1.30:ℝ)) *((U:ℝ)*|s|) := by
  let y := (n:ℝ)/(U:ℝ)+x
  let τ := (ν:ℝ)/(U:ℝ)
  let z := (U:ℝ)*x
  have hU₀ : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have h₀ : (U:ℝ)*y=z+n := by dsimp [y,z]; field_simp [hU₀.ne']; ring
  have h₁ : (U:ℝ)*(y+τ+s) = (z+(U:ℝ)*s)+((n+(ν:ℤ):ℤ):ℝ) := by
    dsimp [z,y,τ]
    push_cast
    field_simp [hU₀.ne']
    ring
  have hVal₀ : value J y=torus U J y z := by
    rw [← tr.diag,h₀]
    simpa only [zsmul_eq_mul,mul_one] using tr.periodicZ y |>.int_mul n z
  have hVal₁ : value J (y+τ+s)=torus U J (y+τ+s) (z+(U:ℝ)*s) := by
    rw [← tr.diag,h₁]
    simpa only [zsmul_eq_mul,mul_one] using
      (tr.periodicZ (y+τ+s)).int_mul (n+(ν:ℤ)) (z+(U:ℝ)*s)
  change |value J (y+τ+s)-value J y| ≤ _
  rw [hVal₁,hVal₀]
  have H := abs_sub_le (torus U J (y+τ+s) (z+(U:ℝ)*s)) (torus U J (y+τ+s) z) (torus U J y z)
  have H₀ := tr.shiftZ (y+τ+s) z (z+(U:ℝ)*s)
  rw [show z+(U:ℝ)*s-z=(U:ℝ)*s by ring,abs_mul,abs_of_pos hU₀] at H₀
  have H₁ := tr.shiftX y (y+τ+s) z
  rw [show y+τ+s-y=τ+s by ring] at H₁
  linarith only [H,H₀,H₁]

end Flow.Transmission
end KAM.III
