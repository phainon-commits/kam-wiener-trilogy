import KAM.I.FormalFourierDegree
import KAM.I.ShellRowsJetExp
/-! Substitution of the common nilpotent scalar into time coefficients. -/
noncomputable section
namespace KAM.I.Shell.Temporal
open Coeff.Laurent
open Strip (spike conv mode)
open KAM.I.Jet

variable {n : ℕ} {a b : Coeffs}

def clock (n : ℕ) : Coeff.Jet ℂ n := ∑ i : Fin n, label n i
def time (n : ℕ) : RingAt n :=
  algebraMap (Coeff.Jet ℂ n) (RingAt n) (clock n)

theorem clock_succ (n : ℕ) :
    clock (n+1) = liftLabel n (clock n) + label (n+1) (Fin.last n) := by
  rw [clock,Fin.sum_univ_castSucc,clock,map_sum]
  simp only [label_castSucc]

theorem top_clock (n m : ℕ) :
    (Coeff.Mask.all n).coefficient (clock n ^ m) =
      if m = n then (n.factorial:ℂ) else 0 := by
  induction n generalizing m with
  | zero =>
    have h : clock 0 = 0 := by simp [clock]
    rw [h]
    cases m with
    | zero => rw [pow_zero,if_pos rfl,Nat.factorial_zero,Nat.cast_one]; rfl
    | succ m => rw [zero_pow (by omega),Coeff.Mask.coefficient_zero,if_neg (by omega)]
  | succ n ih =>
    let u : TrivSqZeroExt (Coeff.Jet ℂ n) (Coeff.Jet ℂ n) := clock (n+1)
    have hf : u.fst = clock n := by
      unfold u
      rw [clock_succ,label_last]
      change (TrivSqZeroExt.inl (clock n) + TrivSqZeroExt.inr (1:Coeff.Jet ℂ n)).fst = _
      simp
    have hs : u.snd = 1 := by
      unfold u
      rw [clock_succ,label_last]
      change (TrivSqZeroExt.inl (clock n) + TrivSqZeroExt.inr (1:Coeff.Jet ℂ n)).snd = _
      simp
    change componentAddHom (Coeff.Mask.all n) ((u^m).snd) = _
    rw [TrivSqZeroExt.snd_pow,hf,hs,smul_eq_mul,mul_one,map_nsmul,
      componentAddHom_apply,ih]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.pred_succ,Nat.succ.injEq,nsmul_eq_mul]
      by_cases hm : m=n
      · subst m
        simp [Nat.factorial_succ]
      · simp [hm]

theorem time_nil (n : ℕ) : time n ^ (n+1) = 0 := by
  apply body_zero_pow
  rw [time,scalar_single,body,scalarMap_single,clock,map_sum]
  simp only [label_body,Finset.sum_const_zero,AddMonoidAlgebra.single_zero]

def readMode (n : ℕ) (j : ℤ) : RingAt n →+ Coeff.Jet ℂ n where
  toFun u := u.coeff j
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sub_series (T : RingAt n) (N : ℕ) (a : Coeffs) :
    sub T N a = ∑ i ∈ Finset.range N, T^i * atom n (a i) := by
  induction N generalizing a with
  | zero => simp [sub]
  | succ N ih =>
    rw [sub_step,ih,Finset.sum_range_succ',add_comm,pow_zero,one_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [shift,pow_succ',mul_assoc]

theorem top_sub (n : ℕ) (ha : finite a) (j : ℤ) :
    (Coeff.Mask.all n).coefficient ((sub (time n) (n+1) a).coeff j) =
      (n.factorial:ℂ) * a n j := by
  change componentAddHom (Coeff.Mask.all n) (readMode n j (sub (time n) (n+1) a)) = _
  rw [sub_series,map_sum,map_sum]
  have he (i : ℕ) :
      componentAddHom (Coeff.Mask.all n) (readMode n j (time n^i * atom n (a i))) =
        a i j * (if i=n then (n.factorial:ℂ) else 0) := by
    change (Coeff.Mask.all n).coefficient ((time n^i * atom n (a i)).coeff j) = _
    rw [time,← map_pow,scalar_single,AddMonoidAlgebra.coeff_single_mul_apply,neg_zero,zero_add,
      atom,scalarMap_coeff,encode_coeff (ha i),mul_comm,Coeff.Mask.coefficient_scalar_mul,top_clock]
  simp_rw [he]
  simp [mul_ite,mul_comm]

end KAM.I.Shell.Temporal
