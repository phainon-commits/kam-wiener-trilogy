import KAM.Supplement.BandOff
import KAM.III.ProfilePhaseEval

/-! The phase in radians obtained from the observed physical lattice. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile
open Wiener (X proj)
open scoped ComplexConjugate

theorem band_flat_real {u : Seq} (hu : RealSeq u) (ω : ℝ) : RealSeq (flat ω u) :=
  (hu.solved_minus ω).solved_plus ω

def bandPhase (P M : ℕ) (L : ℝ) (u : Seq)
    (hu : RealSeq u) (h₀ : u 0 = 0) : Phase where
  seq j := if j.natAbs ≤ M then ((2*Real.pi*L:ℝ):ℂ)*u (j*(P:ℤ)) else 0
  weighted := by
    unfold Wiener.Mem
    apply summable_of_ne_finset_zero (s := Wiener.indices M)
    intro i hi
    have hn : ¬i.natAbs ≤ M := fun h => hi ((Wiener.mem_indices M i).mpr h)
    simp [hn]
  real := by
    intro i
    by_cases hi : i.natAbs ≤ M
    · simp only [Int.natAbs_neg,if_pos hi,neg_mul,hu (i*(P:ℤ)),map_mul,Complex.conj_ofReal]
    · simp [Int.natAbs_neg,hi]
  mean_zero := by simp [h₀]

theorem bandPhase_degree (P M : ℕ) (L : ℝ) (u : Seq) (hu : RealSeq u) (h₀ : u 0 = 0) :
    degree M (bandPhase P M L u hu h₀) := by
  intro i hi
  exact if_neg (not_le.mpr hi)

theorem bandPhase_displacement {P M : ℕ} (hP : 0 < P) {L : ℝ} (hL : 0 < L)
    (u : Seq) (hu : RealSeq u) (h₀ : u 0 = 0)
    (hcut : ∀ j : ℤ, M < j.natAbs → u (j*(P:ℤ)) = 0) :
    phaseDisplacement P L (bandPhase P M L u hu h₀) = Lattice.keep P u := by
  funext i
  by_cases hi : (P:ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := hi
    rw [mul_comm (P:ℤ),phaseDisplacement_row hP]
    have hDiv : (P:ℤ) ∣ j*(P:ℤ) := dvd_mul_left _ _
    rw [Lattice.keep,Set.indicator_of_mem (show j*(P:ℤ) ∈ Lattice.multiples P from hDiv)]
    have hc : ((2*Real.pi*L:ℝ):ℂ) ≠ 0 := by
      exact_mod_cast (show 2*Real.pi*L ≠ 0 from (by positivity : 0 < 2*Real.pi*L).ne')
    by_cases hj : j.natAbs ≤ M
    · simp only [bandPhase,if_pos hj]
      exact mul_div_cancel_left₀ _ hc
    · simp only [bandPhase,if_neg hj,zero_div,hcut _ (lt_of_not_ge hj)]
  · rw [phaseDisplacement,if_neg hi,Lattice.keep,
      Set.indicator_of_notMem (show i ∉ Lattice.multiples P from hi)]

theorem bandPhase_sparse {P M s : ℕ} (L : ℝ) (u : Seq) (hu : RealSeq u) (h₀ : u 0 = 0)
    (G : X) (h : lattice P s G) (hs : ∀ j : ℕ, 0 < j →
      G.val ((j:ℤ)*(P:ℤ)) = 0 → u ((j:ℤ)*(P:ℤ)) = 0) :
    sparse s (bandPhase P M L u hu h₀) := by
  obtain ⟨S,hS,hLat⟩ := h
  refine ⟨S,hS,?_⟩
  intro j hj hnonzero
  apply hLat j hj
  intro hz
  exact hnonzero (by simp only [bandPhase,hs j hj hz,mul_zero,ite_self])

end KAM.Supplement
