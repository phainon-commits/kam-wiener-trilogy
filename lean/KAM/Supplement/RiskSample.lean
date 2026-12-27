import KAM.Supplement.RiskPair
import KAM.Supplement.BandTransfer
import KAM.III.SharpMid

/-! Transfer a score on the observation to every physical input in its fibre. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

def sampleCap (ω : ℝ) (P Q : ℕ) (ok : X → Prop) (z : ℝ) : Prop :=
  ∀ G : X, ‖G‖ ≤ rad P → ok G → proj (cut P) G = G → ∀ L : ℕ,
    (Q:ℝ)/2 ≤ L → (L:ℝ) ≤ 2*(Q:ℝ) → sampleScore P Q L (axis ω r 0 G) ≤ z

def rawCap (ω : ℝ) (P Q : ℕ) (ok : X → Prop) (z : ℝ) : Prop :=
  ∀ f : X, ‖f‖ ≤ rad P → ok (proj (cut P) f) → ∀ L : ℕ,
    (Q:ℝ)/2 ≤ L → (L:ℝ) ≤ 2*(Q:ℝ) → sampleScore P Q L (axis ω r 0 f) ≤ z

def clipCost (P Q : ℕ) (R : ℝ) : ℝ :=
  Profile.mass * (2*π*(2*Q)*(scale P Q*R))

theorem sampleCap.to_raw {γ C z R : ℝ} {ok : X → Prop}
    (hs : sampleCap ω P Q ok z)
    (a : Assumptions ω 2 γ r 0) (h : Shell.Regime ω 2 γ C r)
    (ht : rad P ≤ Shell.small 2 C r) (hc : coverage ω P Q (fun _ => True) R) :
    rawCap ω P Q ok (z+clipCost P Q R) := by
  intro f hf ho L hl hl'
  let g := proj (cut P) f
  have hg := (Wiener.proj_norm (cut P) f).trans hf
  let u := axis ω r 0 f
  let v := axis ω r 0 g
  have hu : Mem 0 u := (History.Loud.full_axis a h (hf.trans ht)).mem
  have hv : Mem 0 v := (History.Loud.full_axis a h (hg.trans ht)).mem
  have hx : size 0 (u-v) = ‖Shell.actual ω r 0 f - Shell.actual ω r 0 g‖ := by
    rw [Jet.unpack_norm 0,map_sub]
    simp [u,v,axis,Strip.size,Strip.mass,Strip.weight,Wiener.size,Wiener.weight]
  refine (band_sample_perturb hu hv (Jet.unpack_real _ _).2 (Jet.unpack_real _ _).2 P Q L).trans ?_
  refine add_le_add (hs g hg ho (Wiener.proj_idem _ _) L hl hl') ?_
  unfold clipCost
  rw [hx]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hl' (by positivity)) (hc f hf trivial)
      (norm_nonneg _) (by positivity)) mass_nonneg

lemma rawCap.focused {z δ : ℝ} {ok : X → Prop} {L : ℕ} {γ C : ℝ}
    (hc : rawCap ω P Q ok z) (a : Assumptions ω 2 γ r 0) (h : Shell.Regime ω 2 γ C r)
    (ht : rad P ≤ Shell.small 2 C r) (hg : ‖G‖ ≤ rad P) (ho : ok (proj (cut P) G))
    (hd : δ ≤ 1/16) (hf : Sharp.Focus Q L δ) :
    Sharp.ProfileBound P Q (carrier (L:ℤ) (axis ω r 0 G)) z := by
  have hq := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) Q)
  obtain ⟨hl,hr⟩ := abs_le.mp hf
  have hb := hc G hg ho L (by linarith [Nat.cast_nonneg (α:=ℝ) Q])
    (by linarith [Nat.cast_nonneg (α:=ℝ) Q])
  intro T
  have hs := band_sample_summable (History.Loud.full_axis a h (hg.trans ht)).mem
    (Jet.unpack_real _ _).2 P Q L
  exact (hs.sum_le_tsum T (fun i _ => mul_nonneg (weight_nonneg i) (norm_nonneg _))).trans hb

end KAM.Supplement
