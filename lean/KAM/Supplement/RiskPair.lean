import KAM.Supplement.RiskPath

/-! Lower tests and upper coverage for the two normalized physical errors. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


variable {γ C x y : ℝ} {ok : X → Prop}

def pairGap (ω : ℝ) (P Q : ℕ) (ok : X → Prop) (x : ℝ) : Prop :=
  ∃ G f g : X, ok G ∧ ‖f‖ ≤ rad P ∧ ‖g‖ ≤ rad P ∧
    proj (cut P) f = G ∧ proj (cut P) g = G ∧
    2*scale P Q*x ≤ ‖Shell.actual ω r 0 f - Shell.actual ω r 0 g‖

theorem pairGap.mono (hh : pairGap ω P Q ok x) {ok' : X → Prop}
    (h : ∀ u, ok u → ok' u) : pairGap ω P Q ok' x := by
  obtain ⟨G,f,g,ho,w⟩ := hh
  exact ⟨G,f,g,h G ho,w⟩

theorem risk_sandwich (hp : 0 < P) (hq : 0 < Q) (h0 : ok 0)
    (hh : pairGap ω P Q ok x) (hc : coverage ω P Q ok y) :
    x ≤ riskJ ω P Q ok ∧ riskJ ω P Q ok ≤ riskB ω P Q ok ∧ riskB ω P Q ok ≤ y := by
  obtain ⟨G,f,g,ho,hf,hg,hf',hg',hh⟩ := hh
  have h₀ : Recovery.feasible (proj (cut P)) ok (rad P) 0 :=
    ⟨by simpa using (rad_pos hp).le,by simpa using h0⟩
  have hs : scale P Q*x ≤ actualJ ω r 0 (cut P) ok (rad P) ∧
      actualJ ω r 0 (cut P) ok (rad P) ≤ actualB ω r 0 (cut P) ok (rad P) ∧
      actualB ω r 0 (cut P) ok (rad P) ≤ scale P Q*y := by
    apply Recovery.sandwich h₀ (fun f hf => hc f hf.1 hf.2)
    intro A a ha
    have hh' := Recovery.pair_le (f:=f) (g:=g) ⟨hf,by rw [hf']; exact ho⟩
      ⟨hg,by rw [hg']; exact ho⟩ (hf'.trans hg'.symm) ha
    linarith only [hh, hh']
  have hD := scale_pos hp hq
  exact ⟨(le_div_iff₀ hD).mpr (by rw [mul_comm]; exact hs.1),
    div_le_div_of_nonneg_right hs.2.1 hD.le,
    (div_le_iff₀ hD).mpr (by rw [mul_comm]; exact hs.2.2)⟩

theorem coverage.risks (hc : coverage ω P Q ok y) (hp : 0 < P) (hq : 0 < Q) (h0 : ok 0) :
    riskJ ω P Q ok ≤ y ∧ riskB ω P Q ok ≤ y := by
  have h0' : ‖(0:X)‖ ≤ rad P := by simpa using (rad_pos hp).le
  have hh : pairGap ω P Q ok 0 :=
    ⟨0,0,0,h0,h0',h0',map_zero _,map_zero _,by simp⟩
  have hs := risk_sandwich hp hq h0 hh hc
  exact ⟨hs.2.1.trans hs.2.2,hs.2.2⟩

theorem pairGap.risks (hh : pairGap ω P Q ok x)
    (a : Assumptions ω 2 γ r 0) (h : Shell.Regime ω 2 γ C r)
    (hp : 0 < P) (hq : 0 < Q) (hs : rad P ≤ Shell.small 2 C r) (h0 : ok 0) :
    x ≤ riskJ ω P Q ok ∧ x ≤ riskB ω P Q ok := by
  obtain ⟨R,hR⟩ := actual_bounded a h (rad_pos hp) hs
  have hc : coverage ω P Q ok ((R+R)/scale P Q) := by
    intro f hf _
    rw [mul_div_cancel₀ _ (scale_pos hp hq).ne']
    exact (norm_sub_le _ _).trans (add_le_add (hR f hf)
      (hR _ ((Wiener.proj_norm _ f).trans hf)))
  have hb := risk_sandwich hp hq h0 hh hc
  exact ⟨hb.1,hb.1.trans hb.2.1⟩

end KAM.Supplement
