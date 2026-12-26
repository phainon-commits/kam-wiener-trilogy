import KAM.II.TransferSpec
import KAM.II.ColumnMass
import KAM.I.WaveLinear

/-! Real and imaginary unit columns recover the full unit complex column. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

namespace Transfer
variable {N : ℕ} {P Q B t : ℝ} {w : Window ω N}

open scoped ComplexConjugate

variable {V U : Strip.Seq}

def Polar (ω r s : ℝ) (f : X) (L : ℕ) (V U : Strip.Seq) : Prop :=
  ∀ (z : ℂ) (hz : ‖z‖ = 1) (i : ℤ),
    Jet.unpack s (column ω r s f (cosine L z hz)) i =
      ((↑((L:ℝ)^(-r)):ℂ)*z/2) * V i + ((↑((L:ℝ)^(-r)):ℂ)*conj z/2) * U i

theorem polar_actual (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hl : 0 < L) (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f) {b : Strip.Seq}
    (hb : Mem ((1/64:ℝ)/L) b) (ha : conv (jacobi ω (axis ω r s f)) b = unit)
    (hn : 1/2 ≤ ‖b 0‖) :
    let u := axis ω r s f
    Polar ω r s f L (JacobiResponse ω u b (carrier (L:ℤ) u))
      (JacobiResponse ω u b (carrier (-(L:ℤ)) u)) := by
  intro u z hz i
  have hu := shrink_solution (finite_prefix h a.irr a.out hl hf hp).1
    (show (1/64:ℝ)/L ≤ (1/32:ℝ)/L from div_le_div_of_nonneg_right (by norm_num) (by positivity))
  let G := Jet.unpack r (cosine L z hz)
  have hG : Jet.Supported {(L:ℤ),-(L:ℤ)} G := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [G,cosine_unpack r hl,hi.1,hi.2]
  have hne : (L:ℤ) ≠ -(L:ℤ) := by omega
  let ρ := (1/64:ℝ)/L
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hh : Band ω (r-s) 1 1 (ρ/2) := ⟨a.irr,a.bdd,le_rfl,le_rfl,by positivity⟩
  have hv := hh.response_add (show 0 ≤ ρ-ρ/2/1-ρ/2/1 by linarith) hu.deriv hb
    ((mem_carrier hu.mem hρ.le (L:ℤ)).scale (G (L:ℤ))).1
    ((mem_carrier hu.mem hρ.le (-(L:ℤ))).scale (G (-(L:ℤ)))).1
  rw [column_jacobi h a.irr a.out hl hf hp (cosine_proj hl z hz) hb ha hn,
    Jet.compose_sum hG,Finset.sum_insert (by simpa using hne),Finset.sum_singleton,
    carrier_terms,carrier_terms,hv,response_scale,response_scale,Pi.add_apply,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  unfold G
  rw [cosine_unpack r hl,cosine_unpack r hl,if_pos rfl,if_neg hne.symm,if_pos rfl]

def pairSize (ω r s : ℝ) (f : X) (L : ℕ) :=
  ‖column ω r s f (cosine L 1 norm_one)‖ +
    ‖column ω r s f (cosine L Complex.I Complex.norm_I)‖

namespace Polar
variable (p : Polar ω r s f L V U)
include p

theorem recover (i : ℤ) :
    let x := Jet.unpack s (column ω r s f (cosine L 1 norm_one))
    let y := Jet.unpack s (column ω r s f (cosine L Complex.I Complex.norm_I))
    (↑((L:ℝ)^(-r)):ℂ) * V i = x i - Complex.I * y i ∧
      (↑((L:ℝ)^(-r)):ℂ) * U i = x i + Complex.I * y i := by
  dsimp only
  rw [p 1 norm_one i,p Complex.I Complex.norm_I i,map_one,Complex.conj_I]
  constructor <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem neg_norm (i : ℤ) :
    (L:ℝ)^(-r)*‖U i‖ = (L:ℝ)^(-r)*‖V (-i)‖ := by
  have he' : (↑((L:ℝ)^(-r)):ℂ) * U i = conj ((↑((L:ℝ)^(-r)):ℂ) * V (-i)) := by
    rw [(p.recover i).2,(p.recover (-i)).1,map_sub,map_mul,Complex.conj_I,
      (Jet.unpack_real _ _).2 i,(Jet.unpack_real _ _).2 i]
    simp
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ (L:ℝ)^(-r) by positivity),Complex.norm_conj] using congrArg norm he'

theorem lower (hm : Wiener.Mem (Wiener.weight s) V) :
    charge r s L V ≤ pairSize ω r s f L := by
  let x := column ω r s f (cosine L 1 norm_one)
  let y := column ω r s f (cosine L Complex.I Complex.norm_I)
  have hx : Summable (fun i => Wiener.weight s i * ‖Jet.unpack s x i‖) :=
    Wiener.mem_coeff (Wiener.weight_pos s) x.val
  have hy : Summable (fun i => Wiener.weight s i * ‖Jet.unpack s y i‖) :=
    Wiener.mem_coeff (Wiener.weight_pos s) y.val
  have hv : Summable (fun i => Wiener.weight s i * ‖V i‖) := hm
  change charge r s L V ≤ ‖x‖ + ‖y‖
  rw [Jet.unpack_norm s x,Jet.unpack_norm s y,charge,Wiener.size,Wiener.size,Wiener.size,
    ← hx.tsum_add hy,← tsum_mul_left]
  apply (hv.mul_left _).tsum_le_tsum _ (hx.add hy)
  intro i
  have hi := (congrArg norm (p.recover i).1).trans_le (norm_sub_le _ _)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    norm_mul,Complex.norm_I,one_mul] at hi
  rw [mul_left_comm,← mul_add]
  exact mul_le_mul_of_nonneg_left hi (Wiener.weight_pos _ _).le

theorem upper (hm : Wiener.Mem (Wiener.weight s) V) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖column ω r s f (cosine L z hz)‖ ≤ charge r s L V := by
  let x := column ω r s f (cosine L z hz)
  let m := fun i => Wiener.weight s i * ‖V i‖
  have hx : Summable (fun i => Wiener.weight s i * ‖Jet.unpack s x i‖) :=
    Wiener.mem_coeff (Wiener.weight_pos s) x.val
  have hv : Summable m := hm
  have hv' : Summable (fun i => m (-i)) := (Equiv.neg ℤ).summable_iff.mpr hv
  have hh (i : ℤ) : Wiener.weight s i * ‖Jet.unpack s x i‖ ≤
      ((L:ℝ)^(-r)/2) * (m i + m (-i)) := by
    have hi := (congrArg norm (p z hz i)).trans_le (norm_add_le _ _)
    simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ (L:ℝ)^(-r) by positivity),Complex.norm_conj,hz,mul_one,
      show ‖(2:ℂ)‖ = 2 by norm_num] at hi
    apply (mul_le_mul_of_nonneg_left hi (Wiener.weight_pos _ _).le).trans_eq
    unfold m
    rw [Wiener.weight_neg]
    linear_combination (Wiener.weight s i / 2) * p.neg_norm i
  have ht := hx.tsum_le_tsum hh ((hv.add hv').mul_left _)
  have hn : ∑' i, m (-i) = ∑' i, m i := (Equiv.neg ℤ).tsum_eq m
  rw [tsum_mul_left,hv.tsum_add hv',hn] at ht
  change ‖x‖ ≤ _
  rw [Jet.unpack_norm s x]
  exact ht.trans_eq (show _ = (L:ℝ)^(-r) * (∑' i, m i) by ring)

end Polar
end Transfer
end KAM.II
