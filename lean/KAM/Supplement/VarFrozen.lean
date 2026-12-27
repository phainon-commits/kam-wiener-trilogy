import KAM.Supplement.VarParam
import KAM.Supplement.VarAverageScore

noncomputable section
namespace KAM.Supplement

open KAM.I.Strip KAM.III.Profile Filter MeasureTheory
open scoped ComplexConjugate Topology

theorem varWave_dilate (k r : ℤ) (x : ℝ) :
    wave k (((r:ℝ)*x:ℝ):ℂ) = wave (k*r) x := by
  unfold wave mode
  push_cast
  congr 1
  ring

def varVector {s : ℕ} (b : ℤ) (f : VarFreq s) : Option (Fin s) → ℤ
  | none => b
  | some i => f.q i

def varFrozenArg {s : ℕ} (a : Fin s → ℂ) (v : Option (Fin s) → ℝ) : ℂ :=
  (∑ i, (a i * wave 1 (v (some i)) + conj (a i)*wave (-1) (v (some i)))) * Complex.I

def varFrozen {s : ℕ} (a : Fin s → ℂ) (v : Option (Fin s) → ℝ) : ℂ :=
  wave 1 (v none) * Complex.exp (varFrozenArg a v)

def varRotate {s : ℕ} (a : Fin s → ℂ) (v : Option (Fin s) → ℝ) (i : Fin s) : ℂ :=
  a i * wave 1 (v (some i))

theorem varFrozen_offset_eq {s : ℕ} (a : Fin s → ℂ) (v : Option (Fin s) → ℝ)
    (b : ℤ) (f : VarFreq s) (x : ℝ) :
    varFrozen a (fun i => (varVector b f i:ℝ)*x+v i) =
      wave 1 (v none) * varCarrier b (varArray f (varRotate a v)) x := by
  have hk (i : Fin s) (k : ℤ) :
      wave k ((((f.q i:ℝ)*x+v (some i)):ℝ):ℂ) =
      wave (k*(f.q i:ℤ)) x * wave k (v (some i)) := by
    rw [Complex.ofReal_add,wave_translate]
    exact congrArg (fun z => z*wave k (v (some i))) (varWave_dilate k (f.q i) x)
  have harg : varFrozenArg a (fun i => (varVector b f i:ℝ)*x+v i) =
      ((varArray f (varRotate a v)).val x : ℂ)*Complex.I := by
    have hreal : eval (varArray f (varRotate a v)).seq x =
        ((varArray f (varRotate a v)).val x:ℂ) := ((varArray f (varRotate a v)).real.eval_real x).symm
    rw [← hreal, varArray_eval]
    unfold varFrozenArg
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [varVector,varRotate,Int.cast_natCast,map_mul,wave_conjugate]
    rw [hk i 1,hk i (-1),one_mul,neg_mul,one_mul]
    ring
  have hb : wave 1 ((((b:ℝ)*x+v none):ℝ):ℂ) = wave b x * wave 1 (v none) := by
    rw [Complex.ofReal_add,wave_translate,varWave_dilate,one_mul]
  rw [varFrozen,harg]
  change wave 1 ((((b:ℝ)*x+v none):ℝ):ℂ) * _ = _
  rw [hb]
  unfold varCarrier phaseExp
  ring

theorem varFrozen_trace_eq {s : ℕ} (a : Fin s → ℂ) (b : ℤ) (f : VarFreq s) :
    varTrace (varFrozen a) (varVector b f) = varCarrier b (varArray f a) := by
  funext x
  have he : varRotate a (0:Option (Fin s) → ℝ) = a := by funext i; simp [varRotate]
  simpa [varTrace,he] using
    varFrozen_offset_eq a (0:Option (Fin s) → ℝ) b f x

theorem varFrozen_unit {s : ℕ} (a : Fin s → ℂ) (v : Option (Fin s) → ℝ) :
    ‖varFrozen a v‖ = 1 := by
  let f : VarFreq s := ⟨fun i => i.val+1, fun _ => by omega, fun i j h => by apply Fin.ext; exact Nat.add_right_cancel h⟩
  have h := varFrozen_offset_eq a v 0 f 0
  simp only [mul_zero,zero_add] at h
  rw [h,norm_mul,wave_real,varCarrier_norm,mul_one]

theorem varCoord_laurent {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (l : ℤ) :
    VarLaurent (fun x : ι → ℝ => wave l (x i)) := by
  have he : (fun x : ι → ℝ => wave l (x i)) = fun x => (1:ℂ)*varChar (Pi.single i l) x := by
    funext x
    rw [one_mul,varChar]
    have hh : (∑ j, ((Pi.single i l : ι → ℤ) j : ℝ) * x j) = (l:ℝ)*x i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [hh,varWave_dilate,one_mul]
  rw [he]
  exact varLaurent_term _ _

theorem varFrozenArg_laurent {s : ℕ} (a : Fin s → ℂ) : VarLaurent (varFrozenArg a) := by
  unfold varFrozenArg
  apply varLaurent_mul _ (varLaurent_const Complex.I)
  apply varLaurent_sum
  intro i _
  exact varLaurent_add
    (varLaurent_mul (varLaurent_const (a i)) (varCoord_laurent (some i) 1))
    (varLaurent_mul (varLaurent_const (conj (a i))) (varCoord_laurent (some i) (-1)))

theorem varFrozen_continuous {s : ℕ} (a : Fin s → ℂ) : Continuous (varFrozen a) := by
  unfold varFrozen
  exact ((wave_continuous 1).comp (continuous_apply none)).mul
    (Complex.continuous_exp.comp (varLaurent_continuous (varFrozenArg_laurent a)))

theorem varFrozen_approx {s : ℕ} (a : Fin s → ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ G, VarLaurent G ∧ ∀ x, ‖varFrozen a x-G x‖ ≤ ε := by
  have hB (x : Option (Fin s) → ℝ) :
      ‖varFrozenArg a x‖ ≤ ∑ i, (‖a i‖+‖a i‖) := by
    unfold varFrozenArg
    rw [norm_mul,Complex.norm_I,mul_one]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_add_le _ _).trans (by simp only [norm_mul,wave_real,mul_one,Complex.norm_conj]; exact le_rfl)
  obtain ⟨G,hG,h⟩ := varLaurent_exp_approx (varFrozenArg_laurent a) hB hε
  refine ⟨fun x => wave 1 (x none) * G x,
    varLaurent_mul (varCoord_laurent none 1) hG, fun x => ?_⟩
  rw [varFrozen,← mul_sub,norm_mul,wave_real,one_mul]
  exact h x

theorem varFrozen_avg_le {s : ℕ} (a : Fin s → ℂ) (b : ℤ) (f : VarFreq s)
    (u : Option (Fin s) → ℤ) :
    weightedScore (varAverage (varFrozen a) (varVector b f) u) ≤ Zsharp s := by
  apply varAverage_score_le (varFrozen_continuous a) (fun x => (varFrozen_unit a x).le)
  intro y
  let v := fun i => (u i:ℝ)*y
  have he : (fun x => varOffset (varFrozen a) (varVector b f) u x y) =
      (fun x => wave 1 (v none) * varCarrier b (varArray f (varRotate a v)) x) :=
    funext (varFrozen_offset_eq a v b f)
  rw [he]
  exact (unit_multiplier_score (varArray f (varRotate a v)) b (wave_real (v none) 1)).trans_le
    (B_le_Zsharp (varArray_sparse f (varRotate a v)) b)

theorem varArray_val_diff {s : ℕ} (f : VarFreq s) (a c : Fin s → ℂ) (x : ℝ) :
    |(varArray f a).val x-(varArray f c).val x| ≤ ∑ i, (‖a i-c i‖+‖a i-c i‖) := by
  unfold Phase.val
  rw [← Complex.sub_re,varArray_eval,varArray_eval,← Finset.sum_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  have he :
      (a i * wave (f.q i:ℤ) x + conj (a i) * wave (-(f.q i:ℤ)) x) -
      (c i * wave (f.q i:ℤ) x + conj (c i) * wave (-(f.q i:ℤ)) x) =
      (a i-c i)*wave (f.q i:ℤ) x+conj (a i-c i)*wave (-(f.q i:ℤ)) x := by
    rw [map_sub]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (by simp only [norm_mul,wave_real,mul_one,Complex.norm_conj]; exact le_rfl)

theorem varArray_score_diff {s : ℕ} (f : VarFreq s) (a c : Fin s → ℂ) (b : ℤ) :
    |B b (varArray f a)-B b (varArray f c)| ≤
      KAM.III.Profile.mass * ∑ i, (‖a i-c i‖+‖a i-c i‖) := by
  let p := varArray f a
  let q := varArray f c
  let D := ∑ i, (‖a i-c i‖+‖a i-c i‖)
  have h (x : ℝ) : ‖varCarrier b p x - varCarrier b q x‖ ≤ D := by
    unfold varCarrier phaseExp
    rw [← mul_sub,norm_mul,wave_real,one_mul]
    exact (radians_lipschitz _ _).trans (varArray_val_diff f a c x)
  have h₁ := varScore_perturb (varCarrier_continuous b p) (varCarrier_continuous b q)
    (fun x => (varCarrier_norm b p x).le) (fun x => (varCarrier_norm b q x).le) h
  have h₂ := varScore_perturb (varCarrier_continuous b q) (varCarrier_continuous b p)
    (fun x => (varCarrier_norm b q x).le) (fun x => (varCarrier_norm b p x).le)
    (fun x => by rw [norm_sub_rev]; exact h x)
  rw [varCarrier_score,varCarrier_score] at h₁ h₂
  change |B b p-B b q| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end KAM.Supplement
