import KAM.III.SharpLow
import KAM.III.ProfileClusterMain

/-! Paying for the visible prefix uniformly in t and the unknown tail. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

def compose (A B : ℝ) := A+B+3*A*B

theorem compose_nn {B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ compose A B := by
  unfold compose
  positivity

theorem compose_le {B x : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : 0 ≤ x) (hx' : x ≤ 3) :
    (1+A*x)*(1+B*x) ≤ 1+compose A B*x := by
  have ht := mul_nonneg (mul_nonneg ha hb) (mul_nonneg hx (sub_nonneg.mpr hx'))
  unfold compose
  linarith only [ht]

theorem mass_pay {m e B : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e) (hb : 0 ≤ B)
    (ht : B*t ≤ 1) :
    (t-m)*(1+B*(m+e)) ≤ t*(1+B*e) := by
  linarith only [mul_le_mul_of_nonneg_right ht hm,mul_nonneg (mul_nonneg hb hm) (add_nonneg hm he)]

theorem pay_visible {m e B Λ v : ℝ} (hm : 0 ≤ m) (hmt : m ≤ t)
    (he : 0 ≤ e) (hb : 0 ≤ B) (hl : 0 ≤ Λ) (ht : B*t ≤ 1)
    (hv : 4*Real.pi^2*v ≤ Λ*(1+B*(m+e))) :
    4*Real.pi^2*(t-m)*v ≤ t*Λ*(1+B*e) := by
  have hu := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hmt)
  have hh := mul_le_mul_of_nonneg_left (mass_pay hm he hb ht) hl
  linarith only [hu,hh]

theorem bill_sum {y Λ V e x B D : ℝ}
    (hV : 0 ≤ V) (hΛ : V ≤ Λ) (he : 0 ≤ e) (hx : e ≤ x) (hx' : x ≤ 3)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hy : y ≤ Λ*(1+A*x)*(1+B*x)+D*V*e) :
    y ≤ Λ*(1+(compose A B+D)*x) := by
  have hu := mul_le_mul_of_nonneg_left (compose_le ha hb (he.trans hx) hx') (hV.trans hΛ)
  have hv := mul_le_mul (mul_le_mul_of_nonneg_left hΛ hd) hx he (mul_nonneg hd (hV.trans hΛ))
  linarith only [hu,hv,hy]

theorem nonlinear_range (hp : 0 < P) (hk : P ≤ N+1) :
    error P ≤ clusterNonlinearError P N ∧ clusterNonlinearError P N ≤ 2 := by
  have ht : (P:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hk
  have hu := (div_le_one (by positivity : (0:ℝ) < N+1)).mpr ht
  change error P ≤ error P+(P:ℝ)/((N:ℝ)+1) ∧ error P+(P:ℝ)/((N:ℝ)+1) ≤ 2
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith [error_le hp]⟩

theorem linear_error_le (hp : 0 < P) (N : ℕ) :
    clusterLinearError P N ≤ clusterNonlinearError P N :=
  add_le_add (save hp (by norm_num [c₀])) le_rfl

end KAM.III.Sharp
