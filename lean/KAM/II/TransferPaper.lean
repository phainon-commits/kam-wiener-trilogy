import KAM.II.TransferSpecial
import KAM.II.PrefixTheorem

/-! A direct formulation in the weighted complex output norm. The Boolean
selector false retains the full central band. True also imposes P ∣ i. -/
noncomputable section
namespace KAM.II
open I I.Strip
open Wiener (X proj)

namespace Transfer

def normalized (r : ℝ) (L : ℕ) (v : Strip.Seq) :=
  (↑((L:ℝ)^(-r)):ℂ) • v

theorem normalized_size (r s : ℝ) (L : ℕ) (v : Strip.Seq) :
    Wiener.size (Wiener.weight s) (normalized r L v) = charge r s L v := by
  rw [charge,Wiener.size,Wiener.size,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [normalized,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg L) _),mul_left_comm]

def band (ω r : ℝ) (P L : ℕ) (u : Strip.Seq) (fine : Bool) :=
  normalized r L (diagonal ω P L (source L u) fine)

theorem band_formula (ω r : ℝ) (P L : ℕ) (u : Strip.Seq) (fine : Bool) (i : ℤ) :
    band ω r P L u fine i = if retain fine P L i then
      (↑((L:ℝ)^(-r)):ℂ)*(-((↑(chord ω i ^ 2):ℂ)⁻¹)*source L u i) else 0 := by
  simp only [band,normalized,Pi.smul_apply,smul_eq_mul,diagonal,shiftTerm_formula]
  split <;> simp

variable {ω τ γ C r s t M : ℝ} {P Q L : ℕ} {u v : Strip.Seq}

theorem normalized_error (r s : ℝ) (L : ℕ) (v x : Strip.Seq) :
    Wiener.size (Wiener.weight s) (normalized r L v-normalized r L x) =
      charge r s L (v-x) := by
  rw [← normalized_size]
  simp only [normalized,smul_sub]

def Estimates (ω r s : ℝ) (P Q L : ℕ) (u v : Strip.Seq) (t M A D E H : ℝ) : Prop :=
  let G := gain (r-s) P Q L
  let S := projectedMass P L (carrier (L:ℤ) u)
  let size := Wiener.size (Wiener.weight s)
  let c := band ω r P L u false
  let d := band ω r P L u true
  size c ≤ A*M*G ∧
  size (v-c) ≤ E*(1+H*t*M)*G ∧
  G*S ≤ D*size d ∧
  size d ≤ A*S*G ∧
  size (v-d) ≤ E*(1+H*t*S+((L:ℝ)/Q)*M)*G

theorem Approximation.estimates {A D E H : ℝ}
    (h : Approximation ω r s P Q L u v M (H*t) A E D) :
    Estimates ω r s P Q L u (normalized r L v) t M A D E H := by
  unfold Estimates
  dsimp only [band]
  simp only [normalized_error,normalized_size]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [focus,Bool.false_eq_true,if_false] using (h.main false).1
  · simpa only [remainder,focus,spill,Bool.false_eq_true,if_false,add_zero] using (h.error false).1
  · exact (h.main true).2
  · exact (h.main true).1
  · exact (h.error true).1

end Transfer

open Transfer
variable {τ γ r s : ℝ}

theorem lem_transfer (ht : 1 ≤ τ) (hg : 0 < γ) (r s : ℝ) :
    ∃ t₀ A D E H : ℝ, 0 < t₀ ∧ ∀ {ω : ℝ}, Assumptions ω τ γ r s →
      ∀ {N : ℕ} (w : Window ω N) {L : ℕ} {f : X} {t : ℝ},
      w.InRange (r-s) L → ‖f‖ ≤ t → t ≤ t₀ → proj N f = f →
      let u := axis ω r s f
      let M := residueSup w.P (carrier (L:ℤ) u)
      Estimates ω r s w.P w.Q L u (actualComplex ω r s f L) t M A D E H := by
  obtain ⟨C,_,hsml,hreg⟩ := common_regime ht hg r
  refine ⟨min (Shell.small τ C r) (threshold τ γ C r s),mainCost s,
    lowerCost s Window.residueConstant,errorCost γ r s,slopeCost τ γ C r s,
    lt_min hsml (threshold_positive ..),?_⟩
  intro ω a N w L f t hr hf hu hp
  obtain ⟨_,_,b,_,_,_,he,ha,_⟩ :=
    w.transfer_special a (hreg a) hr hf (le_min_iff.mp hu).1 (le_min_iff.mp hu).2 hp
  rw [he]
  exact ha.estimates

end KAM.II
