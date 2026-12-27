import KAM.Supplement.VarStable
import KAM.Supplement.VarBase

noncomputable section
namespace KAM.Supplement

open KAM.I.Strip Filter
open scoped Topology BigOperators

def varChar {ι : Type*} [Fintype ι] (k : ι → ℤ) (x : ι → ℝ) : ℂ :=
  wave 1 ((∑ i, (k i:ℝ) * x i : ℝ):ℂ)

theorem varChar_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    varChar (0 : ι → ℤ) x = 1 := by simp [varChar]

theorem varChar_add {ι : Type*} [Fintype ι] (k l : ι → ℤ) (x : ι → ℝ) :
    varChar (k+l) x = varChar k x * varChar l x := by
  unfold varChar
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    Complex.ofReal_add, wave_translate]

theorem varChar_continuous {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    Continuous (varChar k) :=
  (wave_continuous 1).comp
    (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i)))

theorem varChar_line {ι : Type*} [Fintype ι] (k r : ι → ℤ) (x : ℝ) :
    varChar k (fun i => (r i:ℝ)*x) = wave (varDot k r) x := by
  have he : (∑ i, (k i:ℝ)*((r i:ℝ)*x)) = (varDot k r:ℝ)*x := by
    simp only [varDot,Int.cast_sum,Int.cast_mul,Finset.sum_mul,mul_assoc]
  rw [varChar,he]
  unfold wave mode
  push_cast
  congr 1
  ring

theorem varChar_lines {ι : Type*} [Fintype ι] (k r u : ι → ℤ) (x y : ℝ) :
    varChar k (fun i => (r i:ℝ)*x+(u i:ℝ)*y) =
      wave (varDot k r) x * wave (varDot k u) y := by
  have he : varChar k (fun i => (r i:ℝ)*x+(u i:ℝ)*y) =
      varChar k (fun i => (r i:ℝ)*x) * varChar k (fun i => (u i:ℝ)*y) := by
    simp only [varChar,mul_add,Finset.sum_add_distrib,Complex.ofReal_add,wave_translate]
  rw [he,varChar_line,varChar_line]

def VarLaurent {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (k : Fin n → ι → ℤ),
    ∀ x, F x = ∑ l, c l * varChar (k l) x

theorem varLaurent_fin {ι I : Type*} [Fintype ι] [Fintype I]
    (c : I → ℂ) (k : I → ι → ℤ) :
    VarLaurent (fun x => ∑ l, c l * varChar (k l) x) := by
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,c ∘ e,k ∘ e,fun x => ?_⟩
  exact (Equiv.sum_comp e (fun l => c l * varChar (k l) x)).symm

theorem varLaurent_term {ι : Type*} [Fintype ι] (a : ℂ) (k : ι → ℤ) :
    VarLaurent (fun x => a*varChar k x) := by
  refine ⟨1,fun _ => a,fun _ => k,fun x => ?_⟩
  simp

theorem varLaurent_const {ι : Type*} [Fintype ι] (a : ℂ) :
    VarLaurent (fun _ : ι → ℝ => a) := by
  simpa only [varChar_zero,mul_one] using varLaurent_term a (0:ι → ℤ)

theorem varLaurent_add {ι : Type*} [Fintype ι] {F G : (ι → ℝ) → ℂ}
    (hf : VarLaurent F) (hg : VarLaurent G) : VarLaurent (fun x => F x + G x) := by
  obtain ⟨n,c,k,h⟩ := hf
  obtain ⟨m,d,l,hh⟩ := hg
  have he : (fun x => F x+G x) = fun x =>
      ∑ i : Fin n ⊕ Fin m, (Sum.elim c d) i * varChar ((Sum.elim k l) i) x := by
    funext x
    rw [Fintype.sum_sum_type,h,hh]
    rfl
  rw [he]
  exact varLaurent_fin _ _

theorem varLaurent_mul {ι : Type*} [Fintype ι] {F G : (ι → ℝ) → ℂ}
    (hf : VarLaurent F) (hg : VarLaurent G) : VarLaurent (fun x => F x * G x) := by
  obtain ⟨n,c,k,h⟩ := hf
  obtain ⟨m,d,l,hh⟩ := hg
  have he : (fun x => F x*G x) = fun x =>
      ∑ i : Fin n × Fin m, (c i.1*d i.2) * varChar (k i.1+l i.2) x := by
    funext x
    rw [Fintype.sum_prod_type,h,hh,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [varChar_add]
    ring
  rw [he]
  exact varLaurent_fin _ _

theorem varLaurent_sum {ι I : Type*} [Fintype ι] (S : Finset I)
    (F : I → (ι → ℝ) → ℂ) (h : ∀ i ∈ S, VarLaurent (F i)) :
    VarLaurent (fun x => ∑ i ∈ S, F i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using varLaurent_const (ι:=ι) (0:ℂ)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact varLaurent_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem varLaurent_pow {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℂ}
    (h : VarLaurent F) (n : ℕ) : VarLaurent (fun x => F x^n) := by
  induction n with
  | zero => simpa only [pow_zero] using varLaurent_const (ι:=ι) (1:ℂ)
  | succ n ih => simpa only [pow_succ] using varLaurent_mul ih h

theorem varLaurent_exp_approx {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℂ}
    (h : VarLaurent F) {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ G, VarLaurent G ∧ ∀ x, ‖Complex.exp (F x)-G x‖ ≤ ε := by
  let a := fun n : ℕ => M^n/n.factorial
  have ha : Summable a := (NormedSpace.expSeries_div_hasSum_exp M).summable
  have ht : Tendsto (fun N : ℕ => ∑' k, a (k+N)) atTop (𝓝 0) := tendsto_sum_nat_add a
  obtain ⟨N,hN⟩ := ((tendsto_order.1 ht).2 ε hε).exists
  let G := fun x => ∑ n ∈ Finset.range N, ((n.factorial:ℂ)⁻¹) * (F x)^n
  refine ⟨G,varLaurent_sum _ _ (fun n _ =>
    varLaurent_mul (varLaurent_const ((n.factorial:ℂ)⁻¹)) (varLaurent_pow h n)),?_⟩
  intro x
  let f := fun n : ℕ => (F x)^n/(n.factorial:ℂ)
  have hf : HasSum f (Complex.exp (F x)) := by
    simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (F x)
  have hshift : Summable (fun n => f (n+N)) := (summable_nat_add_iff N).2 hf.summable
  have he : ‖Complex.exp (F x)-G x‖ = ‖∑' n, f (n+N)‖ := by
    rw [← hf.tsum_eq,← hf.summable.sum_add_tsum_nat_add N]
    have hg : G x = ∑ n ∈ Finset.range N, f n := by simp [G,f,div_eq_inv_mul]
    rw [hg,add_sub_cancel_left]
  rw [he]
  have hbound (n : ℕ) : ‖f (n+N)‖ ≤ a (n+N) := by
    dsimp [f,a]
    rw [norm_div,norm_pow,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM x) _) (by positivity)
  have ha' := (summable_nat_add_iff N).2 ha
  have hfn := ha'.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  exact (norm_tsum_le_tsum_norm hfn).trans ((hfn.tsum_le_tsum hbound ha').trans hN.le)

end KAM.Supplement
