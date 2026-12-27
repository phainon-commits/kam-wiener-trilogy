import KAM.Supplement.ColumnDecay
import KAM.Supplement.ColumnRows

/-! A coarse full-ball estimate first, then a second pass with the actual observation. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

def errorsAtMost (ω : ℝ) (P Q : ℕ) (ok : X → Prop) (y : ℝ) : Prop :=
  riskJ ω P Q ok ≤ y ∧ riskB ω P Q ok ≤ y

def errorsAtLeast (ω : ℝ) (P Q : ℕ) (ok : X → Prop) (x : ℝ) : Prop :=
  x ≤ riskJ ω P Q ok ∧ x ≤ riskB ω P Q ok

def transferLaw (ω : ℝ) (p q : ℕ → ℕ) (d : ℕ → ℝ) : Prop :=
  ∀ {z : ℝ}, W ≤ z → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ j in atTop, ∀ ok : X → Prop,
    ok 0 → sampleCap ω (p j) (q j) ok (z+ε/4) →
    errorsAtMost ω (p j) (q j) ok (max z (d j)+ε)

def upperWindow (ω : ℝ) (P Q : ℕ) (A : ℝ) : Prop :=
  ∀ {R x : ℝ} {ok : X → Prop}, 3 ≤ x → x ≤ R → rowCap ω P Q x →
  rawCap ω P Q ok x → coverage ω P Q ok (x+columnLoss P A R)

theorem rawCap.mono {x y : ℝ} {ok : X → Prop} (h : rawCap ω P Q ok x) (he : x ≤ y) :
    rawCap ω P Q ok y :=
  fun f hf ho L hl hl' => (h f hf ho L hl hl').trans he

theorem rawCap.all {γ C : ℝ} (a : Assumptions ω 2 γ r 0)
    (h : Shell.Regime ω 2 γ C r) (ht : rad P ≤ Shell.small 2 C r)
    {x : ℝ} (hx : 12 ≤ x) :
    rawCap ω P Q (fun _ => True) x := by
  intro f hf _ L _ _
  have hr : RealSeq (axis ω r 0 f) := (Jet.unpack_real _ _).2
  have hu := (History.Loud.full_axis a h (hf.trans ht)).mem
  refine le_trans ?_ (mass_lt.le.trans hx)
  exact (band_sample_summable hu hr P Q L).tsum_le_tsum
    (fun j => mul_le_of_le_one_right (weight_nonneg j) (band_sample_row_unit hu hr L _))
    weight_summable

theorem physical_upper_window {hw : Irrational ω} {A C : ℝ} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (ha : 0 ≤ A)
    (hw' : ColumnWindow ω (h.P j) (h.Q j) C A) :
    upperWindow ω (h.P j) (h.Q j) A := by
  intro R x ok hx hr hl hc
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hx' : 0 ≤ x := le_trans (by norm_num) hx
  have hR := hx'.trans hr
  have hne : 0 ≤ columnLoss (h.P j) A R :=
    (show 0 ≤ Sharp.lowCost A*R*(0+Sharp.error (h.P j)) from
        mul_nonneg (mul_nonneg (Sharp.lowCost_pos ha).le hR)
          (add_nonneg le_rfl (Sharp.error_pos hp).le)).trans
      (column_loss_le hp ha hR le_rfl (rad_pos hp).le).1
  exact coverage_of_columns h.data reg hp hq hw'.small (add_nonneg hx' hne)
    (physical_columns h reg j ha hw' hx hr hl hc)

theorem transfer_one {A R γ C z d ε : ℝ}
    (hp : 0 < P) (hq : 0 < Q)
    (a : Assumptions ω 2 γ r 0) (h : Shell.Regime ω 2 γ C r)
    (ht : rad P ≤ Shell.small 2 C r) (hu : upperWindow ω P Q A)
    (hz : W ≤ z) (he : 0 < ε) (hR : 12 ≤ R)
    (hr : max z d+ε/2 ≤ R) (hl : rowCap ω P Q (max W d+ε/2))
    (hloss : columnLoss P A R ≤ min 1 (ε/2))
    (hclip : clipCost P Q (R+1) ≤ ε/4) {ok : X → Prop} (ho : ok 0)
    (hc : sampleCap ω P Q ok (z+ε/4)) :
    errorsAtMost ω P Q ok (max z d+ε) := by
  have hZ : max W d+ε/2 ≤ max z d+ε/2 := add_le_add_left (max_le_max hz le_rfl) _
  have hZ' : 3 ≤ max z d+ε/2 := by linarith [peak_lower,le_max_left z d]
  have hcoarse := hu (by linarith : 3 ≤ R) le_rfl (hl.mono (hZ.trans hr))
    (rawCap.all a h ht hR)
  have hc' : coverage ω P Q (fun _ => True) (R+1) := by
    intro f hf _
    exact (hcoarse f hf trivial).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (hloss.trans (min_le_left _ _)) _) (scale_pos hp hq).le)
  have hraw := hc.to_raw a h ht hc'
  have hz' : z+ε/4+clipCost P Q (R+1) ≤ max z d+ε/2 := by
    linarith only [hclip,le_max_left z d]
  have hfinal := hu hZ' hr (hl.mono hZ) (hraw.mono hz')
  have hy : max z d+ε/2+columnLoss P A R ≤ max z d+ε := by
    linarith only [hloss.trans (min_le_right _ _)]
  have hb := hfinal.risks hp hq ho
  exact ⟨hb.1.trans hy,hb.2.trans hy⟩

end KAM.Supplement
