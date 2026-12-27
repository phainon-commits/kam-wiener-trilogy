import KAM.Supplement.VarExpBound

noncomputable section
namespace KAM.Supplement

open KAM.I.Strip KAM.III.Profile Filter Set
open scoped Topology

def varCompactNorm (z : ℂ) : ℝ := ‖z‖/(1+‖z‖)

theorem varCompactNorm_nonneg (z : ℂ) : 0 ≤ varCompactNorm z := by
  unfold varCompactNorm
  positivity

theorem varCompactNorm_le_one (z : ℂ) : varCompactNorm z ≤ 1 := by
  unfold varCompactNorm
  exact (div_le_one₀ (by positivity)).2 (by linarith)

theorem varCompactNorm_bdd {a : ℕ → ℂ} {v : ℝ} (hv₀ : 0 ≤ v) (hv : v < 1)
    (ht : Tendsto (fun n => varCompactNorm (a n)) atTop (𝓝 v)) :
    ∃ M ≥ 0, ∀ᶠ n in atTop, ‖a n‖ ≤ M := by
  let w := (1+v)/2
  have hw₀ : 0 < w := by dsimp [w]; linarith
  have hw₁ : 0 < 1-w := by dsimp [w]; linarith
  have hvw : v < w := by dsimp [w]; linarith
  refine ⟨w/(1-w), by positivity, ?_⟩
  filter_upwards [(tendsto_order.1 ht).2 _ hvw] with n hn
  apply (le_div_iff₀ hw₁).2
  have hh : ‖a n‖ < w*(1+‖a n‖) :=
    (div_lt_iff₀ (by positivity : 0 < 1+‖a n‖)).1 hn
  nlinarith only [hh]

theorem varCompactNorm_top {a : ℕ → ℂ}
    (ht : Tendsto (fun n => varCompactNorm (a n)) atTop (𝓝 1)) :
    Tendsto (fun n => ‖a n‖) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  let w := max M 0
  have hw : 0 ≤ w := le_max_right _ _
  have hMw : M ≤ w := le_max_left _ _
  have he : w/(1+w) < 1 := (div_lt_one₀ (by positivity)).2 (by linarith)
  filter_upwards [(tendsto_order.1 ht).1 _ he] with n hn
  refine hMw.trans ?_
  change w/(1+w) < ‖a n‖/(1+‖a n‖) at hn
  have hh := (div_lt_div_iff₀ (by positivity : 0<1+w)
    (by positivity : 0<1+‖a n‖)).1 hn
  nlinarith only [hh]

theorem varAmplitude_good_bound {s : ℕ} (a : ℕ → Fin s → ℂ)
    (v : Fin s → Icc (0:ℝ) 1)
    (ht : ∀ i, Tendsto (fun n => varCompactNorm (a n i)) atTop (𝓝 (v i:ℝ))) :
    ∃ M ≥ 0, ∀ᶠ n in atTop, ∀ i, ‖if (v i:ℝ)=1 then 0 else a n i‖ ≤ M := by
  classical
  have h (i : Fin s) : ∃ M ≥ 0, ∀ᶠ n in atTop, ‖if (v i:ℝ)=1 then 0 else a n i‖ ≤ M := by
    by_cases hi : (v i:ℝ)=1
    · exact ⟨0,le_rfl,Eventually.of_forall fun n => by simp [hi]⟩
    · have hv : (v i:ℝ)<1 := lt_of_le_of_ne (v i).property.2 hi
      obtain ⟨M,hM,hb⟩ := varCompactNorm_bdd (v i).property.1 hv (ht i)
      exact ⟨M,hM,by simpa [hi] using hb⟩
  choose M hM hB using h
  refine ⟨∑ i, M i,Finset.sum_nonneg (fun i _ => hM i),?_⟩
  have he := (eventually_all_finset (Finset.univ : Finset (Fin s))).2 (fun i _ => hB i)
  filter_upwards [he] with n hn i
  exact (hn _ (Finset.mem_univ _)).trans (Finset.single_le_sum (fun j _ => hM j)
    (Finset.mem_univ i))

theorem varArray_rate_lb {s : ℕ} (f : VarFreq s) (a : Fin s → ℂ) (i : Fin s) :
    (f.q i:ℝ)*‖a i‖ ≤ phaseRate (varArray f a) := by
  obtain ⟨d,hd⟩ := sparse_has_degree (varArray_sparse f a)
  have hs : Summable (fun j : ℤ => |(j:ℝ)| * ‖(varArray f a).seq j‖) := by
    apply summable_of_ne_finset_zero (s:=Finset.Icc (-(d:ℤ)) (d:ℤ))
    intro j hj
    have hh : d < j.natAbs := by
      by_contra! hh
      apply hj
      rw [Finset.mem_Icc,← abs_le,Int.abs_eq_natAbs]
      exact_mod_cast hh
    simp [hd j hh]
  have H := hs.le_tsum (f.q i:ℤ) (fun _ _ => by positivity)
  rw [varArray_at,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)] at H
  exact H

def varBadCoeff {s : ℕ} (I : Finset (Fin s)) (a : Fin s → ℂ) (i : Fin s) : ℂ :=
  if i ∈ I then a i else 0

def varBadDegree {s : ℕ} (I : Finset (Fin s)) (f : VarFreq s) : ℕ := I.sup f.q

theorem varBad_degree {s : ℕ} (I : Finset (Fin s)) (f : VarFreq s) (a : Fin s → ℂ) :
    degree (varBadDegree I f) (varArray f (varBadCoeff I a)) := by
  apply varArray_degree
  intro i hi
  have hI : i ∈ I := by by_contra h; exact hi (if_neg h)
  exact Finset.le_sup (f:=f.q) hI

theorem varBad_rate_pos {s : ℕ} {I : Finset (Fin s)} (hI : I.Nonempty) (f : VarFreq s)
    (a : Fin s → ℂ) (h : ∀ i ∈ I, 1≤‖a i‖) :
    0 < phaseRate (varArray f (varBadCoeff I a)) := by
  obtain ⟨i,hi⟩ := hI
  have hb := varArray_rate_lb f (varBadCoeff I a) i
  rw [varBadCoeff,if_pos hi] at hb
  exact (mul_pos (Nat.cast_pos.mpr (f.pos i)) (zero_lt_one.trans_le (h i hi))).trans_le hb

theorem varBad_ratio {s : ℕ} {I : Finset (Fin s)} (hI : I.Nonempty)
    (f : ℕ → VarFreq s) (a : ℕ → Fin s → ℂ)
    (hTop : ∀ i ∈ I, Tendsto (fun n => ‖a n i‖) atTop atTop)
    (hpos : ∀ n i, i ∈ I → 1≤‖a n i‖) :
    Tendsto (fun n => (varBadDegree I (f n):ℝ) /
      phaseRate (varArray (f n) (varBadCoeff I (a n)))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := (eventually_all_finset I).2
    (fun i hi => (tendsto_atTop.1 (hTop i hi)) (ε⁻¹+1))
  filter_upwards [he] with n hn
  let R := phaseRate (varArray (f n) (varBadCoeff I (a n)))
  have hR : 0 < R := varBad_rate_pos hI (f n) (a n) (hpos n)
  change dist ((varBadDegree I (f n):ℝ)/R) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hR]
  obtain ⟨i,hi,hd⟩ := Finset.exists_mem_eq_sup I hI (f n).q
  have hd' : varBadDegree I (f n) = (f n).q i := hd
  rw [hd']
  have hh := varArray_rate_lb (f n) (varBadCoeff I (a n)) i
  rw [varBadCoeff,if_pos hi] at hh
  have hq : 0 < ((f n).q i:ℝ) := Nat.cast_pos.mpr ((f n).pos i)
  calc
    ((f n).q i:ℝ) = ε*(((f n).q i:ℝ)*ε⁻¹) := by field_simp
    _ < ε*(((f n).q i:ℝ)*(ε⁻¹+1)) := by gcongr; linarith
    _ ≤ ε*R := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (hn i hi) hq.le).trans hh) hε.le

end KAM.Supplement
