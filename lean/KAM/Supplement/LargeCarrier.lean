import KAM.Supplement.LargeScale
import KAM.Supplement.SlopeCarrier

/-! The logarithmic budget bounds every carrier coefficient, uniformly in the row. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


def carrierTest (s P : ℕ) (K : ℝ) : Prop :=
  ∀ {ω : ℝ} {Q N L : ℕ} {G : X} {e : Bool} {a : ℝ} {u : Strip.Seq},
  SlopeWindow ω P Q N → SlopeReady ω P N G e a → (Q:ℝ)/2 ≤ (L:ℝ) →
  few P s G → proj N G = G → Mem 0 u → RealSeq u →
  Mem 0 (D u - modelSlope e ω G) →
  size 0 (D u - modelSlope e ω G) ≤ K*slopeLoss e P (jetA ω G N) (jetC ω G N) →
  ∀ i : ℤ, ‖carrier (L:ℤ) u i‖ < 0.003

theorem carrier_test (s : ℕ) {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ p : ℝ in atTop, ∀ P : ℕ, (P:ℝ) = p → carrierTest s P K := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.002)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/16))
  filter_upwards [sparse_carrier_bound s (K+8),ht] with p hc ht'
  rintro n rfl ω q n' l g e a u h hs hl hf hg hu hr hm hd
  have hp := zero_lt_one.trans_le h.large
  have hq := lt_of_lt_of_le (show 0 < (n:ℝ)^(1.72:ℝ) / 2 by positivity) h.lower
  have hL : 0 < l := by exact_mod_cast (show (0:ℝ) < l by linarith)
  have hD := (hm.add (mem_from_cut (model_cut e ω hg))).1
  rw [sub_add_cancel] at hD
  have hs' := retain_norm hf e ω hg hs.mass (hs.pos h) (hs.half h (by linarith only [ht']))
  exact hc hu hr hD hL (mul_pos (by positivity) (hs.pos h)) hs'
    (retain_count (by exact_mod_cast hp) s) le_rfl (hs.degree h hl hk)
    (hs.error h hk hg hm hd)

end KAM.Supplement
