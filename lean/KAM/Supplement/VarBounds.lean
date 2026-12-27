import KAM.Supplement.Defs
import KAM.III.ProfileLogEval

noncomputable section
namespace KAM.Supplement

open KAM.III.Profile Filter Set
open scoped Topology ComplexConjugate

theorem degree_zero_phase (d : ℕ) : degree d Phase.zero :=
  fun _ _ => rfl

theorem sparse_zero_phase (s : ℕ) : sparse s Phase.zero := by
  refine ⟨∅, by simp, ?_⟩
  intro q _ h
  exact (h rfl).elim

theorem degree_mono {d e : ℕ} (h : d ≤ e) {p : Phase} (hp : degree d p) :
    degree e p := fun j hj => hp j (h.trans_lt hj)

theorem sparse_mono {s t : ℕ} (h : s ≤ t) {p : Phase} (hp : sparse s p) :
    sparse t p := by
  obtain ⟨S, hS, hmem⟩ := hp
  exact ⟨S, hS.trans h, hmem⟩

theorem degree_sparse {d : ℕ} {p : Phase} (hp : degree d p) : sparse d p := by
  refine ⟨Finset.Icc 1 d, by rw [Nat.card_Icc]; omega, ?_⟩
  intro q hq hn
  rw [Finset.mem_Icc]
  refine ⟨hq, ?_⟩
  by_contra! hd
  exact hn (hp _ (by simpa only [Int.natAbs_natCast] using hd))

theorem sparse_has_degree {n : ℕ} {p : Phase} (hp : sparse n p) :
    ∃ d, degree d p := by
  obtain ⟨S, _, hS⟩ := hp
  let d := S.sup id
  refine ⟨d, ?_⟩
  intro j hj
  have hlarge : (|j| : ℤ) = (j.natAbs : ℤ) := Int.abs_eq_natAbs j
  have hz : p.seq (j.natAbs:ℤ) = 0 := by
    by_contra h
    have hh := hS j.natAbs ((Nat.zero_le d).trans_lt hj) h
    exact (not_lt_of_ge (Finset.le_sup (f := id) hh)) hj
  rcases le_total 0 j with hj'|hj'
  · rw [← hlarge, abs_of_nonneg hj'] at hz
    exact hz
  · rw [← hlarge, abs_of_nonpos hj', p.real] at hz
    have hh := congrArg (starRingEnd ℂ) hz
    simpa only [starRingEnd_self_apply,map_zero] using hh

theorem Zd_candidates_bdd (d : ℕ) :
    BddAbove {z : ℝ | ∃ (b : ℤ) (p : Phase), degree d p ∧ B b p = z} := by
  refine ⟨K, ?_⟩
  rintro _ ⟨b,p,_,rfl⟩
  exact B_le_K b p

theorem Zsharp_candidates_bdd (s : ℕ) :
    BddAbove {z : ℝ | ∃ (b : ℤ) (p : Phase), sparse s p ∧ B b p = z} := by
  refine ⟨K, ?_⟩
  rintro _ ⟨b,p,_,rfl⟩
  exact B_le_K b p

theorem Zd_candidates_nonempty (d : ℕ) :
    {z : ℝ | ∃ (b : ℤ) (p : Phase), degree d p ∧ B b p = z}.Nonempty :=
  ⟨W,1,Phase.zero,degree_zero_phase d,B_zero 1⟩

theorem Zsharp_candidates_nonempty (s : ℕ) :
    {z : ℝ | ∃ (b : ℤ) (p : Phase), sparse s p ∧ B b p = z}.Nonempty :=
  ⟨W,1,Phase.zero,sparse_zero_phase s,B_zero 1⟩

theorem B_le_Zd {d : ℕ} {p : Phase} (hp : degree d p) (b : ℤ) : B b p ≤ Zd d :=
  le_csSup (Zd_candidates_bdd d) ⟨b,p,hp,rfl⟩

theorem B_le_Zsharp {s : ℕ} {p : Phase} (hp : sparse s p) (b : ℤ) : B b p ≤ Zsharp s :=
  le_csSup (Zsharp_candidates_bdd s) ⟨b,p,hp,rfl⟩

theorem W_le_Zd (d : ℕ) : W ≤ Zd d :=
  le_csSup (Zd_candidates_bdd d) ⟨1,Phase.zero,degree_zero_phase d,B_zero 1⟩

theorem W_le_Zsharp (s : ℕ) : W ≤ Zsharp s :=
  le_csSup (Zsharp_candidates_bdd s) ⟨1,Phase.zero,sparse_zero_phase s,B_zero 1⟩

theorem Zd_le_K (d : ℕ) : Zd d ≤ K :=
  csSup_le (Zd_candidates_nonempty d) (fun _ ⟨b,p,_,he⟩ => he ▸ B_le_K b p)

theorem Zsharp_le_K (s : ℕ) : Zsharp s ≤ K :=
  csSup_le (Zsharp_candidates_nonempty s) (fun _ ⟨b,p,_,he⟩ => he ▸ B_le_K b p)

theorem Zd_mono : Monotone Zd := by
  intro d e h
  exact csSup_le (Zd_candidates_nonempty d) (fun _ ⟨b,p,hp,he⟩ =>
    he ▸ B_le_Zd (degree_mono h hp) b)

theorem Zsharp_mono : Monotone Zsharp := by
  intro s t h
  exact csSup_le (Zsharp_candidates_nonempty s) (fun _ ⟨b,p,hp,he⟩ =>
    he ▸ B_le_Zsharp (sparse_mono h hp) b)

theorem Zd_le_Zsharp (d : ℕ) : Zd d ≤ Zsharp d :=
  csSup_le (Zd_candidates_nonempty d) (fun _ ⟨b,_p,hp,he⟩ =>
    he ▸ B_le_Zsharp (degree_sparse hp) b)

private theorem phase_eq_zero_of_seq {_p : Phase} (h : ∀ j, _p.seq j=0) : _p = Phase.zero := by
  have he : _p.seq = Phase.zero.seq := funext h
  cases _p
  cases he
  rfl

theorem Zd_zero : Zd 0 = W := by
  refine le_antisymm (csSup_le (Zd_candidates_nonempty 0) ?_) (W_le_Zd 0)
  rintro _ ⟨b,p,hp,rfl⟩
  have he := phase_eq_zero_of_seq (_p:=p) (fun j => by
    by_cases hj : j=0
    · simpa [hj] using p.mean_zero
    · exact hp _ (by omega))
  rw [he,B_zero]
  exact w_peak b

theorem Zsharp_zero : Zsharp 0 = W := by
  refine le_antisymm (csSup_le (Zsharp_candidates_nonempty 0) ?_) (W_le_Zsharp 0)
  rintro _ ⟨b,p,⟨S,hS,hmem⟩,rfl⟩
  have hs : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
  have hd : degree 0 p := by
    intro j hj
    have hn : p.seq (j.natAbs:ℤ) = 0 := by
      by_contra h
      simpa [hs] using hmem _ hj h
    rw [← Int.abs_eq_natAbs] at hn
    rcases le_total 0 j with h|h
    · rwa [abs_of_nonneg h] at hn
    · rw [abs_of_nonpos h,p.real] at hn
      have hh := congrArg (starRingEnd ℂ) hn
      simpa only [starRingEnd_self_apply,map_zero] using hh
  exact (B_le_Zd hd b).trans_eq Zd_zero

private theorem projected_degree (d : ℕ) (u : KAM.I.Strip.Seq) (hr : KAM.I.Strip.RealSeq u) :
    degree d (projectPhase d u hr) := by
  intro j hj
  simp [projectPhase,phaseProjection,not_le_of_gt hj]

theorem Zd_approx_K : ∃ A ≥ 0, ∀ d : ℕ, 0 < d → K - A * ((d:ℝ)^3)⁻¹ ≤ Zd d := by
  obtain ⟨u,hu,hK⟩ := dual_maximum
  have hw : 0 < W := (by norm_num : 0 < (6.85:ℝ)).trans_le peak_lower
  have hη : ‖u 1/(W:ℂ)‖ = 1 := by
    rw [norm_div,hu 1,Complex.norm_real,Real.norm_of_nonneg hw.le,← W,div_self hw.ne']
  refine ⟨mass*argDecay^2,mul_nonneg mass_nonneg (sq_nonneg _),?_⟩
  intro d hd
  rw [hK]
  refine (projection_payoff hu (logArgument_mem hu) (logArgument_real hu) hη
    (aligned_logArgument hu (exp_logSeq (normalized_mem hu) (normalized_size hu))) hd
    argDecay_nonneg (logArgument_decay hu)).trans ?_
  exact B_le_Zd (projected_degree d (logArgument u) (logArgument_real hu)) 1

theorem Zd_tendsto_K : Tendsto Zd atTop (𝓝 K) := by
  obtain ⟨A,hA,h⟩ := Zd_approx_K
  have hpow : Tendsto (fun d : ℕ => ((d:ℝ)^3)⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x^(-3:ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3)
    have he : (fun d : ℕ => (d:ℝ)^(-3:ℝ)) = fun d : ℕ => ((d:ℝ)^3)⁻¹ := by
      funext d
      rw [show (-3:ℝ) = -(3:ℝ) by ring,Real.rpow_neg (Nat.cast_nonneg d)]
      norm_cast
    rw [← he]
    exact ht.comp tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun d : ℕ => A*((d:ℝ)^3)⁻¹) atTop (𝓝 0) := by
    simpa using hpow.const_mul A
  have hbd : ∀ᶠ d : ℕ in atTop, K-Zd d ≤ A*((d:ℝ)^3)⁻¹ :=
    (eventually_ge_atTop (1:ℕ)).mono fun d hd => by
      linarith only [h d (zero_lt_one.trans_le hd)]
  have hgap : Tendsto (fun d : ℕ => K-Zd d) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun d => sub_nonneg.mpr (Zd_le_K d)) hbd htop
  simpa only [sub_sub_cancel,sub_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => K) atTop (𝓝 K)).sub hgap

theorem Zsharp_tendsto_K : Tendsto Zsharp atTop (𝓝 K) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le Zd_tendsto_K tendsto_const_nhds
    Zd_le_Zsharp Zsharp_le_K

end KAM.Supplement
