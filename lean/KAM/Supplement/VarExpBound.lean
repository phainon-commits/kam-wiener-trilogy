import KAM.Supplement.VarParam
import KAM.III.ProfileTransitionConvolution

noncomputable section
namespace KAM.Supplement

open KAM.I.Strip KAM.III.Profile Filter
open scoped ComplexConjugate Topology

theorem varPair_size (q : ℕ) (a : ℂ) : size 0 (varPair q a) ≤ ‖a‖+‖a‖ := by
  have h₁ : Mem 0 (spike (q:ℤ) a) := summable_spike _ _ _
  have h₂ : Mem 0 (spike (-(q:ℤ)) (conj a)) := summable_spike _ _ _
  have hs₁ : size 0 (spike (q:ℤ) a) = ‖a‖ := by
    unfold size KAM.I.Strip.mass
    rw [sum_spike]
    simp [weight]
  have hs₂ : size 0 (spike (-(q:ℤ)) (conj a)) = ‖a‖ := by
    unfold size KAM.I.Strip.mass
    rw [sum_spike]
    simp [weight]
  unfold varPair
  exact (h₁.add h₂).2.trans_eq (congrArg₂ (·+·) hs₁ hs₂)

theorem varArray_size {s : ℕ} (f : VarFreq s) (a : Fin s → ℂ) :
    size 0 (varArray f a).seq ≤ ∑ i, (‖a i‖+‖a i‖) := by
  classical
  have hh (S : Finset (Fin s)) :
      Mem 0 (∑ i ∈ S, varPair (f.q i) (a i)) ∧
      size 0 (∑ i ∈ S, varPair (f.q i) (a i)) ≤ ∑ i ∈ S, (‖a i‖+‖a i‖) := by
    induction S using Finset.induction_on with
    | empty => simp [mem_zero,size,KAM.I.Strip.mass]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      have hs := (varPair_mem (f.q i) (a i)).add ih.1
      exact ⟨hs.1,hs.2.trans (add_le_add (varPair_size _ _) ih.2)⟩
  exact (hh Finset.univ).2

theorem varPhaseExp_coeff_eq (p : Phase) :
    unitCoeff (phaseExp p) = expSeq (Complex.I • p.seq) := by
  have he := ((p.stripMem.scale Complex.I).1.exp_bound le_rfl).1
  funext j
  have hj := he.fourier le_rfl j
  have hh (x : ℝ) : eval (expSeq (Complex.I • p.seq)) x = phaseExp p x := by
    rw [(p.stripMem.scale Complex.I).1.eval_exp (by simp), eval_scale, phaseExp]
    have he' : eval p.seq x = (p.val x : ℂ) := (p.real.eval_real x).symm
    rw [he',mul_comm]
  simpa only [hh,wave_conjugate,unitCoeff] using hj

theorem varPhaseExp_absSum (p : Phase) :
    (∑' j, ‖unitCoeff (phaseExp p) j‖) ≤ Real.exp (size 0 p.seq) := by
  rw [varPhaseExp_coeff_eq]
  have h := ((p.stripMem.scale Complex.I).1.exp_bound le_rfl).2
  rw [(p.stripMem.scale Complex.I).2, Complex.norm_I,one_mul] at h
  simpa [size,KAM.I.Strip.mass,weight] using h

theorem varArray_add {s : ℕ} (f : VarFreq s) (a c : Fin s → ℂ) :
    varArray f (a+c) = varAddPhase (varArray f a) (varArray f c) := by
  apply varPhase_ext
  change (∑ i : Fin s, varPair (f.q i) ((a+c) i)) =
    (∑ i : Fin s, varPair (f.q i) (a i)) + ∑ i : Fin s, varPair (f.q i) (c i)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  funext j
  simp only [varPair,spike,Pi.add_apply,map_add]
  split_ifs <;> ring

theorem varPhase_score_le_convolution (p q : Phase) (b : ℤ) :
    B b (varAddPhase p q) ≤ KAM.III.Profile.mass *
      Real.exp (size 0 q.seq) * (⨆ j : ℤ, ‖unitCoeff (phaseExp p) j‖) := by
  let E := ⨆ j : ℤ, ‖unitCoeff (phaseExp p) j‖
  have hbdd : BddAbove (Set.range fun j => ‖unitCoeff (phaseExp p) j‖) :=
    ⟨1,by rintro _ ⟨j,rfl⟩; exact coeff_bound (fun x => (phaseExp_norm p x).le) j⟩
  have hE (j : ℤ) : ‖unitCoeff (phaseExp p) j‖ ≤ E := le_ciSup hbdd j
  have he : 0 ≤ E := (norm_nonneg _).trans (hE 0)
  have hq := (phaseExp_fourier_mem q).abs_summable le_rfl
  have hp : Continuous (phaseExp p) := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)
  have hcoeff (k : ℤ) : ‖unitCoeff (phaseExp (varAddPhase p q)) k‖ ≤
      Real.exp (size 0 q.seq) * E := by
    have heq (x : ℝ) : phaseExp (varAddPhase p q) x = phaseExp q (((1:ℤ):ℝ)*x)*phaseExp p x := by
      rw [varPhaseExp_add,Int.cast_one,one_mul,mul_comm]
    rw [funext heq]
    rw [profile_progression_convolution q _ hp (fun x => (phaseExp_norm p x).le) (1:ℤ)]
    have hd (j : ℤ) : ‖unitCoeff (phaseExp q) j * unitCoeff (phaseExp p) (k-j*1)‖ ≤
        ‖unitCoeff (phaseExp q) j‖*E := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hE _) (norm_nonneg _)
    have hS := (hq.mul_right E).of_nonneg_of_le (fun _ => norm_nonneg _) hd
    refine (norm_tsum_le_tsum_norm hS).trans ((hS.tsum_le_tsum hd (hq.mul_right E)).trans ?_)
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (varPhaseExp_absSum q) he
  unfold B KAM.III.Profile.mass
  have hbound (j : ℤ) : w j * ‖unitCoeff (phaseExp (varAddPhase p q)) (j-b)‖ ≤
      w j * (Real.exp (size 0 q.seq)*E) :=
    mul_le_mul_of_nonneg_left (hcoeff _) (weight_nonneg _)
  have hs := (weight_summable.mul_right (Real.exp (size 0 q.seq)*E)).of_nonneg_of_le
    (fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _)) hbound
  rw [mul_assoc,← tsum_mul_right]
  exact hs.tsum_le_tsum hbound (weight_summable.mul_right _)

end KAM.Supplement
