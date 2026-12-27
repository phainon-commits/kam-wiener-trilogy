import KAM.Supplement.RiskLaw
import KAM.Supplement.CountSupport

/-! Normalized recovery errors, with two-sided tests and a varying main term. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {p q : ℕ → ℕ} {d : ℕ → ℝ}

theorem errorsAtMost.bound {y : ℝ} {ok : X → Prop}
    (h : errorsAtMost ω P Q ok y) (l : Loss) : measureError l ω P Q ok ≤ y := by
  cases l
  · exact h.1
  · exact h.2

theorem errorsAtLeast.bound {x : ℝ} {ok : X → Prop}
    (h : errorsAtLeast ω P Q ok x) (l : Loss) : x ≤ measureError l ω P Q ok := by
  cases l
  · exact h.1
  · exact h.2

theorem sampleCap.filter {ok ok' : X → Prop} {z : ℝ} (h : sampleCap ω P Q ok z)
    (hk : ∀ G, ok' G → ok G) : sampleCap ω P Q ok' z :=
  fun G hg ho => h G hg (hk G ho)

/-- All pairs in a late fibre may use the same lower test, regardless of the observation class. -/
def lowerLaw (ω : ℝ) (p q : ℕ → ℕ) : Prop :=
  ∀ᶠ j in atTop, ∀ (ok : X → Prop) (x : ℝ), ok 0 →
    pairGap ω (p j) (q j) ok x → errorsAtLeast ω (p j) (q j) ok x

theorem lower_law_of_regime {γ C : ℝ}
    (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hq : Tendsto (fun j => (q j:ℝ)) atTop atTop)
    (a : Assumptions ω 2 γ r 0) (h : Shell.Regime ω 2 γ C r) :
    lowerLaw ω p q := by
  filter_upwards [hp.eventually_gt_atTop 0,hq.eventually_gt_atTop 0,
    (radius_zero hp).eventually (eventually_le_nhds (Shell.small_pos 2 h.positive r))]
    with j hp' hq' ht
  intro ok x ho hh
  exact hh.risks a h (Nat.cast_pos.mp hp') (Nat.cast_pos.mp hq') ht ho

theorem lower_sparse {hw : Irrational ω} (sp : SparsePairs hw) :
    lowerLaw ω sp.P sp.Q := by
  obtain ⟨C,_,_,hreg⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1) r
  have hq : Tendsto (fun j => (sp.Q j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.cast_le.mpr (den_mono hw (Nat.le_succ _))) (Flow.p_top sp)
  exact lower_law_of_regime (Flow.p_top sp) hq sp.data (hreg sp.data)

def asymptoticRisk (ω : ℝ) (p q : ℕ → ℕ) (ok : ℕ → X → Prop) (M : ℕ → ℝ) : Prop :=
  Tendsto (fun j => riskJ ω (p j) (q j) (ok j)-M j) atTop (𝓝 0) ∧
  Tendsto (fun j => riskB ω (p j) (q j) (ok j)-M j) atTop (𝓝 0)

def riskLimit (ω : ℝ) (p q : ℕ → ℕ) (ok : ℕ → X → Prop) (z : ℝ) : Prop :=
  Tendsto (fun j => riskJ ω (p j) (q j) (ok j)) atTop (𝓝 z) ∧
  Tendsto (fun j => riskB ω (p j) (q j) (ok j)) atTop (𝓝 z)

theorem limit_from_enclosures {M : ℕ → ℝ} {ok : ℕ → X → Prop}
    (hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      errorsAtLeast ω (p j) (q j) (ok j) (M j-ε) ∧
        errorsAtMost ω (p j) (q j) (ok j) (M j+ε)) :
    asymptoticRisk ω p q ok M := by
  have hel (l : Loss) :
      Tendsto (fun j => measureError l ω (p j) (q j) (ok j) - M j) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hh (ε/2) (by positivity)] with j hj
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith only [hj.1.bound l,hj.2.bound l,hε]
  exact ⟨hel .J,hel .B⟩

theorem asymptoticRisk.const {z : ℝ} {ok : ℕ → X → Prop}
    (hh : asymptoticRisk ω p q ok (fun _ => z)) : riskLimit ω p q ok z := by
  have h₁ := hh.1.add_const z
  have h₂ := hh.2.add_const z
  simp only [sub_add_cancel,zero_add] at h₁ h₂
  exact ⟨h₁,h₂⟩

end KAM.Supplement
