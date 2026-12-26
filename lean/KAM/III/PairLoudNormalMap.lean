import KAM.III.PairLoudCompactSlices
import KAM.III.PairLoudInverseTrace
import KAM.III.PairLoudShapes

noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.III.History.Loud

def normalCorrection (z : ℝ×ℝ) : ℝ :=
  interior (-2) (-1) 1 2 z.2 * (stationaryCoordinate z.1 0 z.2-z.2)

def normalMap (η d : ℝ) : ℝ := d+normalCorrection (η,d)

theorem normalMap_inner (η d : ℝ) (hd : |d| ≤ 1) :
    normalMap η d=stationaryCoordinate η 0 d := by
  have h := abs_le.mp hd
  unfold normalMap normalCorrection
  rw [interior_one (by norm_num) (by norm_num) ⟨h.1,h.2⟩,one_mul]
  ring

theorem normalCorrection_small (n : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, |η| < δ →
      IteratedBudget n e (fun d => normalCorrection (η,d)) := by
  apply small_compact_slices (a:=(-2:ℝ)) (b:=2) _ _ _ he
  · exact ((interior_contDiff ..).comp contDiff_snd).mul
      (stationaryCoordinate_smooth.sub contDiff_snd)
  · intro d
    simp [normalCorrection,stationaryCoordinate_at_zero]
  · intro η d h
    unfold normalCorrection
    rw [interior_zero (by norm_num) (by norm_num) h,zero_mul]

/-- A global increasing extension permits the real-line change of variables. -/
theorem normalMap_control {η : ℝ}
    (h : IteratedBudget 3 (1/2) (fun d => normalCorrection (η,d))) :
    (∀ d, 1/2 ≤ deriv (normalMap η) d ∧ deriv (normalMap η) d ≤ 3/2) ∧
    StrictMono (normalMap η) ∧ ∃ v : ℝ → ℝ, ContDiff ℝ 3 v ∧
      Function.RightInverse v (normalMap η) ∧ Function.LeftInverse v (normalMap η) := by
  let f : ℝ → ℝ := fun d => normalCorrection (η,d)
  have hd := h.1.differentiable (by norm_cast)

  have hder (d : ℝ) : deriv (normalMap η) d=1+deriv f d := by
    exact (((hasDerivAt_id d).add (hd d).hasDerivAt).deriv)
  have hD d : 1/2 ≤ deriv (normalMap η) d ∧ deriv (normalMap η) d ≤ 3/2 := by
    have hb := h.2 1 (by decide) d
    change ‖iteratedFDeriv ℝ 1 f d‖ ≤ _ at hb
    rw [norm_iteratedFDeriv_one,← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs] at hb
    rw [hder]
    constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
  have hMon : StrictMono (normalMap η) := strictMono_of_deriv_pos
    (fun d => (by norm_num : (0:ℝ)<1/2).trans_le (hD d).1)
  refine ⟨hD,hMon,?_⟩
  obtain ⟨s,hs,hC,_⟩ := profile_inverse_of_budget 2 (ν:=(1:ℝ)) (v:=f) h (by norm_num)
  let v : ℝ → ℝ := fun x => x+s x
  have hRight : Function.RightInverse v (normalMap η) := by
    intro x
    have hh := hs x
    change s x = -f (x+s x*1) at hh
    change x+s x+f (x+s x)=x
    rw [mul_one] at hh
    linarith only [hh]
  exact ⟨v,contDiff_id.add hC,hRight,fun x => hMon.injective (hRight (normalMap η x))⟩

end KAM.III.History.LoudPhase
