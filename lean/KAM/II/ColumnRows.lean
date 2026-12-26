import KAM.II.ColumnFlat
import KAM.II.CarrierBand

/-! The central positive rows and the symmetric two-band model. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {ρ J σ M : ℝ} {u v b g : Strip.Seq}


def centralRows (L : ℕ) : Finset ℤ := (centralBand L).image Nat.cast

theorem central_mem (hL : 0 < L) {i : ℤ} :
    i ∈ centralRows L ↔ |(i:ℝ)-L| ≤ (L:ℝ)/2 := by
  rw [centralRows,Finset.mem_image]
  constructor
  · rintro ⟨n,hn,rfl⟩
    rw [Int.cast_natCast]
    exact central_real.mp hn
  intro hi
  have hl : 0 < (i:ℝ) := by linarith [(abs_le.mp hi).1,show (0:ℝ) < L by positivity]
  have hj : 0 < i := by exact_mod_cast hl
  refine ⟨i.toNat,?_,Int.toNat_of_nonneg hj.le⟩
  rw [central_real,← Int.cast_natCast,Int.toNat_of_nonneg hj.le]
  exact hi

def portion (ω s : ℝ) (L : ℕ) (g : Strip.Seq) (i : ℤ) :=
  if i ∈ centralRows L then Wiener.weight s i * ‖flat ω g i‖ else 0

theorem summable_portion (ω s : ℝ) (L : ℕ) (g : Strip.Seq) :
    Summable (portion ω s L g) :=
  summable_of_ne_finset_zero (s := centralRows L) (fun i hi => by simp [portion,hi])

theorem sum_portion {N : ℕ} (a : Assumptions ω τ γ r s) (hL : 0 < L) (g : Strip.Seq) :
    (L:ℝ)^(-r) * ∑' i : ℤ, portion ω s L g i =
      rho ω (r-s) N * centralValue ω r s N L g := by
  have hi₀ : Set.InjOn (Nat.cast : ℕ → ℤ) ↑(centralBand L) := by
    intro i _ j _ he
    exact_mod_cast he
  rw [tsum_eq_sum (s := centralRows L) (fun i hi => by simp [portion,hi]),
    centralRows,Finset.sum_image hi₀,Finset.mul_sum,centralValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : 0 < i := by rw [centralBand_iff] at hi; omega
  have hd : (i:ℤ) ∈ centralRows L :=
    Finset.mem_image.mpr ⟨i,hi,rfl⟩
  rw [portion,if_pos hd,Wiener.weight_of_nat hi',flat_norm,centralWeight,
    Real.div_rpow (by positivity) (by positivity),Real.rpow_sub (by positivity),
    Real.rpow_neg (by positivity)]
  have hn := a.rho_pos N
  field_simp

theorem off_band_row (hL : 0 < L) (hr : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u))
    {i : ℤ} (hi : i ∉ centralRows L) :
    ‖carrier (L:ℤ) u i‖ ≤ 2 * ‖conv (D u) (carrier (L:ℤ) u) i‖ := by
  have he := transport_identity hr hu hd (L:ℤ) i
  rw [Int.cast_natCast,abs_of_nonneg (show (0:ℝ) ≤ L by positivity)] at he
  have hh := (not_le.mp (mt (central_mem hL).mpr hi)).le
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < L by positivity)
  linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (carrier (L:ℤ) u i))]

end KAM.II
