import KAM.Supplement.NumDual
import KAM.Supplement.VarFinal

noncomputable section
namespace KAM.Supplement

open KAM.III.Profile

theorem modeSine_val (q : ℕ) (hq : 0 < q) (z x : ℝ) :
    (modeSine q hq z).val x = z*Real.sin (2*Real.pi*q*x) := by
  rw [modeSine_eval,cosinePhase_val,harmonic,
    show 2*Real.pi*((q:ℝ)*x-1/4) = 2*Real.pi*q*x-Real.pi/2 by ring,
    Real.cos_sub_pi_div_two]

theorem modeDualPhase_sine_expression (x : ℝ) :
    modeDualPhase.val x = (9/20:ℝ)*Real.sin (2*Real.pi*x)+
      (3/20:ℝ)*Real.sin (4*Real.pi*x) := by
  unfold modeDualPhase
  rw [varAddPhase_val,modeSine_val,modeSine_val]
  have h₂ : 2*Real.pi*(2:ℝ)*x = 4*Real.pi*x := by ring
  norm_num [modeDualAmplitudeA,modeDualAmplitudeB]
  rw [h₂]

theorem modeSine_seq_pos (q : ℕ) (hq : 0 < q) (z : ℝ) :
    (modeSine q hq z).seq (q:ℤ) = -Complex.I*((z/2:ℝ):ℂ) := by
  unfold modeSine
  exact varArray_at _ _ (0:Fin 1)

theorem modeSine_seq_other {q j : ℕ} (hq : 0 < q) (z : ℝ) (hj : j ≠ q) :
    (modeSine q hq z).seq (j:ℤ) = 0 := by
  unfold modeSine
  exact varArray_zero _ _ (fun _ => hj)

theorem modeDualPhase_two_frequencies :
    modeDualPhase.seq 1 ≠ 0 ∧ modeDualPhase.seq 2 ≠ 0 := by
  have ha (z : ℝ) (hz : z ≠ 0) : -Complex.I*((z/2:ℝ):ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr
      (div_ne_zero hz (by norm_num)))
  constructor
  · change (modeSine 1 (by decide) modeDualAmplitudeA).seq ((1:ℕ):ℤ)+
      (modeSine 2 (by decide) modeDualAmplitudeB).seq ((1:ℕ):ℤ) ≠ 0
    rw [modeSine_seq_pos,modeSine_seq_other (by decide) _ (by decide : (1:ℕ) ≠ 2),add_zero]
    exact ha _ (by norm_num [modeDualAmplitudeA])
  · change (modeSine 1 (by decide) modeDualAmplitudeA).seq ((2:ℕ):ℤ)+
      (modeSine 2 (by decide) modeDualAmplitudeB).seq ((2:ℕ):ℤ) ≠ 0
    rw [modeSine_seq_other (by decide) _ (by decide : (2:ℕ) ≠ 1),modeSine_seq_pos,zero_add]
    exact ha _ (by norm_num [modeDualAmplitudeB])

theorem single_mode_unique_amplitude :
    ∃! z : ℝ, z ∈ Set.Icc 0 1 ∧ B 1 (cosinePhase z) = Zd 1 := by
  let f := harmonicScore 0
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x =>
    (harmonicScore_hasDeriv 0 x).continuousAt)
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) hc.continuousOn
  have he : B 1 (cosinePhase z) = Zd 1 := by
    refine le_antisymm (B_le_Zd (degree_cosinePhase _) 1) ?_
    rw [Zd_one_eq_iSup_cosine]
    apply ciSup_le
    intro y
    rw [← harmonicScore_zero _ y.property.1 y.property.2,← harmonicScore_zero _ hz.1 hz.2]
    exact hmax y.property
  refine ⟨z,⟨hz,he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  by_contra hne
  have hstrict : StrictConcaveOn ℝ (Set.Icc 0 1) f := by
    apply strictConcaveOn_of_deriv2_neg' (convex_Icc _ _) hc.continuousOn
    intro x hx
    have hd (k : ℕ) : deriv (harmonicScore k) = harmonicScore (k+1) :=
      funext fun t => (harmonicScore_hasDeriv k t).deriv
    change deriv (deriv (harmonicScore 0)) x < 0
    rw [hd 0,hd 1]
    exact (modeHarmonicScore_second hx.1 hx.2).trans_lt (by norm_num)
  have hscore : f y = f z := by
    dsimp only [f]
    rw [harmonicScore_zero _ hy.1 hy.2,harmonicScore_zero _ hz.1 hz.2,hy',he]
  obtain ⟨hconv,hsc⟩ := hstrict
  have hm := hconv hy hz (a:=(1/2:ℝ)) (b:=(1/2:ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hdegree := hsc hy hz hne (a:=(1/2:ℝ)) (b:=(1/2:ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hle := isMaxOn_iff.mp hmax _ hm
  rw [hscore] at hdegree
  simp only [smul_eq_mul] at hdegree hle
  linarith only [hle,hdegree]

theorem single_two_full_chain :
    Zsharp 1 = Zd 1 ∧ Zd 1 < B 1 modeDualPhase ∧ B 1 modeDualPhase ≤ Zd 2 ∧ Zd 2 < K := by
  refine ⟨single_two_mode_separation.1,single_two_mode_separation.2.1,
    single_two_mode_separation.2.2,?_⟩
  exact (Zd_le_Zsharp 2).trans_lt ((Zsharp_strictMono (show 2 < (3:ℕ) by decide)).trans_le
    (Zsharp_le_K 3))

end KAM.Supplement
