import KAM.Supplement.VarAmplitudeAux
import KAM.Supplement.VarBounded
import KAM.Supplement.VarGain

noncomputable section
namespace KAM.Supplement

open KAM.I.Strip KAM.III.Profile Filter Set
open scoped Topology

def varGoodCoeff {s : ℕ} (I : Finset (Fin s)) (a : Fin s → ℂ) (i : Fin s) : ℂ :=
  if i ∈ I then 0 else a i

theorem varNoEscapingAmplitude (osc : SparseOsc) {s : ℕ} (f : ℕ → VarFreq s)
    (a : ℕ → Fin s → ℂ) (b : ℕ → ℤ)
    (hscore : Tendsto (fun n => B (b n) (varArray (f n) (a n))) atTop (𝓝 (Zsharp s)))
    (v : Fin s → Icc (0:ℝ) 1)
    (ht : ∀ i, Tendsto (fun n => varCompactNorm (a n i)) atTop (𝓝 (v i:ℝ))) :
    ∃ M ≥ 0, ∀ᶠ n in atTop, ∀ i, ‖a n i‖ ≤ M := by
  classical
  let I := Finset.univ.filter (fun i => (v i:ℝ)=1)
  obtain ⟨M,hM,hGood⟩ := varAmplitude_good_bound a v ht
  have hMem (i : Fin s) : i ∈ I ↔ (v i:ℝ)=1 := by simp [I]
  by_cases hI : I.Nonempty
  · have hTop (i) (hi : i ∈ I) : Tendsto (fun n => ‖a n i‖) atTop atTop :=
      varCompactNorm_top (by simpa only [(hMem i).1 hi] using ht i)
    have hPos : ∀ᶠ n in atTop, ∀ i ∈ I, 1 ≤ ‖a n i‖ :=
      (eventually_all_finset I).2 (fun i hi => (tendsto_atTop.1 (hTop i hi)) 1)
    obtain ⟨N,hN⟩ := eventually_atTop.1 hPos
    let ix := fun n : ℕ => n+N
    have hix : Tendsto ix atTop atTop := tendsto_add_atTop_nat N
    let F := fun n => f (ix n)
    let A := fun n => a (ix n)
    let p := fun n => varArray (F n) (varBadCoeff I (A n))
    let q := fun n => varArray (F n) (varGoodCoeff I (A n))
    have htop' (i) (hi : i ∈ I) : Tendsto (fun n => ‖A n i‖) atTop atTop :=
      (hTop i hi).comp hix
    have hpos (n : ℕ) (i' : Fin s) (hi : i' ∈ I) : 1 ≤ ‖A n i'‖ :=
      hN _ (by dsimp [ix]; omega) i' hi
    have hOsc := osc s p (fun n => varBadDegree I (F n)) (fun _ => varArray_sparse _ _)
      (fun _ => varBad_degree _ _ _)
      (fun n => varBad_rate_pos hI _ _ (fun i hi => hpos n i hi))
      (varBad_ratio hI F A htop' (fun n i hi => hpos n i hi))
    let Z := KAM.III.Profile.mass * Real.exp ((s:ℝ)*(M+M))
    have hUpper : ∀ᶠ n in atTop, B (b (ix n)) (varArray (F n) (A n)) ≤
        Z*(⨆ j : ℤ, ‖unitCoeff (phaseExp (p n)) j‖) := by
      filter_upwards [hix.eventually hGood] with n hn
      have hsum : varBadCoeff I (A n) + varGoodCoeff I (A n) = A n := by
        funext i
        by_cases hi : i ∈ I <;> simp [varBadCoeff,varGoodCoeff,hi]
      have he : varAddPhase (p n) (q n) = varArray (F n) (A n) := by
        unfold p q
        rw [← varArray_add,hsum]
      have h_q (i : Fin s) : ‖varGoodCoeff I (A n) i‖ ≤ M := by
        simpa [varGoodCoeff,A,hMem] using hn i
      have hsize : size 0 (q n).seq ≤ (s:ℝ)*(M+M) := by
        refine (varArray_size _ _).trans ?_
        calc
          _ ≤ ∑ _i : Fin s, (M+M) := Finset.sum_le_sum (fun i _ => add_le_add (h_q i) (h_q i))
          _ = _ := by simp [nsmul_eq_mul]; ring
      have hbdd : BddAbove (Set.range fun j => ‖unitCoeff (phaseExp (p n)) j‖) :=
        ⟨1,by rintro _ ⟨j,rfl⟩; exact coeff_bound (fun x => (phaseExp_norm _ x).le) j⟩
      have hE : 0 ≤ ⨆ j : ℤ, ‖unitCoeff (phaseExp (p n)) j‖ :=
        (norm_nonneg (unitCoeff (phaseExp (p n)) 0)).trans (le_ciSup hbdd 0)
      rw [← he]
      refine (varPhase_score_le_convolution (p n) (q n) (b (ix n))).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsize) mass_nonneg) hE
    have hf := hscore.comp hix
    have hE : Tendsto (fun n => Z*(⨆ j : ℤ, ‖unitCoeff (phaseExp (p n)) j‖)) atTop (𝓝 0) := by
      simpa using hOsc.const_mul Z
    have hz : Zsharp s ≤ 0 := le_of_tendsto_of_tendsto hf hE hUpper
    linarith only [hz,W_le_Zsharp s,peak_lower]
  · have hI' (i : Fin s) : (v i:ℝ) ≠ 1 := fun hi => hI ⟨i,(hMem i).2 hi⟩
    exact ⟨M,hM,hGood.mono (fun n hn i => by simpa [hI' i] using hn i)⟩

theorem var_maximizing_sequence (s : ℕ) :
    ∃ (f : ℕ → VarFreq s) (a : ℕ → Fin s → ℂ) (b : ℕ → ℤ),
      Tendsto (fun n => B (b n) (varArray (f n) (a n))) atTop (𝓝 (Zsharp s)) := by
  classical
  have hScores (n : ℕ) : ∃ (f : VarFreq s) (a : Fin s → ℂ) (b : ℤ),
      Zsharp s - (((n:ℝ)+1)⁻¹) < B b (varArray f a) := by
    have hr : 0 < ((n:ℝ)+1)⁻¹ := by positivity
    obtain ⟨_,⟨b,p,hp,rfl⟩,hh⟩ :=
      exists_lt_of_lt_csSup (Zsharp_candidates_nonempty s)
        (show Zsharp s - (((n:ℝ)+1)⁻¹) < Zsharp s by linarith)
    obtain ⟨f,a,rfl⟩ := varArray_exists hp
    exact ⟨f,a,b,hh⟩
  choose f a b h using hScores
  refine ⟨f,a,b,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
      apply tendsto_atTop.2
      intro R
      exact ((tendsto_atTop.1 tendsto_natCast_atTop_atTop) R).mono fun n hn => by linarith
    exact tendsto_inv_atTop_zero.comp ht
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with n hn
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (B_le_Zsharp (varArray_sparse (f n) (a n)) (b n)))]
  linarith only [h n,hn]

theorem Zsharp_attained_of_sparseOsc (osc : SparseOsc) (s : ℕ) :
    ∃ (b : ℤ) (p : Phase), sparse s p ∧ B b p = Zsharp s := by
  obtain ⟨f,a,b,h⟩ := var_maximizing_sequence s
  let u : ℕ → Fin s → Icc (0:ℝ) 1 :=
    fun n i => ⟨varCompactNorm (a n i),varCompactNorm_nonneg _,varCompactNorm_le_one _⟩
  let _ : CompactSpace (Icc (0:ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨v,φ,hφ,hv⟩ := CompactSpace.tendsto_subseq u
  have hSeq : Tendsto (fun n => B (b (φ n)) (varArray (f (φ n)) (a (φ n)))) atTop (𝓝 (Zsharp s)) :=
    h.comp hφ.tendsto_atTop
  have hT (i : Fin s) : Tendsto (fun n => varCompactNorm (a (φ n) i)) atTop (𝓝 (v i:ℝ)) :=
    by
      have he : Continuous (fun z : Fin s → Icc (0:ℝ) 1 => (z i:ℝ)) :=
        continuous_subtype_val.comp (continuous_apply i)
      simpa [u,Function.comp_def] using he.continuousAt.tendsto.comp hv
  obtain ⟨M,_,hM⟩ := varNoEscapingAmplitude osc (f ∘ φ) (a ∘ φ) (b ∘ φ) hSeq v hT
  exact varBounded_attains (f ∘ φ) (a ∘ φ) (b ∘ φ) ⟨M,hM⟩ hSeq

theorem Zsharp_strictMono_of_sparseOsc (osc : SparseOsc) : StrictMono Zsharp := by
  apply strictMono_nat_of_lt_succ
  intro s
  obtain ⟨b,p,hp,he⟩ := Zsharp_attained_of_sparseOsc osc s
  obtain ⟨q,hq,hgain⟩ := sparse_score_improve hp b (he ▸ W_le_Zsharp s)
  exact he ▸ hgain.trans_le (B_le_Zsharp hq b)

end KAM.Supplement
