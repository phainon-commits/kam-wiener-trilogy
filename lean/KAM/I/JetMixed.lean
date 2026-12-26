import KAM.I.FitLine
import KAM.I.JetActual
import KAM.I.JetTopFormal

/-! Connecting the actual bidisk and the differentiated Fourier recurrence. -/
open Filter Topology Metric
namespace KAM.I.Jet
open Strip
open Wiener (L1)
open Fit (diskCoeff pairCoeff Bidisk)

structure SolutionDisk (ω s : ℝ) (f : Seq) (F : ℂ → L1) : Prop where
  hol : DiffContOnCl ℂ F (ball 0 1)
  bounded : ∃ B : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z‖ ≤ B
  zero : F 0 = 0
  centered : ∀ t : ℝ, 0 < t → t ≤ 1 → read s (F t) 0 = 0
  eqn : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ k, k ≠ 0 →
    delta ω (read s (F t)) k = (t:ℂ)*Strip.compose f (read s (F t)) k

variable {ω s : ℝ} {T : Finset ℤ} {F G : ℂ → L1} {f e : Seq}

theorem SolutionDisk.identify (h : SolutionDisk ω s f F)
    (hω : Irrational ω) (hs : 0 ≤ s) (hf : Supported T f) (n : ℕ) :
    read s (diskCoeff F n) = formal ω T f n n := by
  obtain ⟨B,hb⟩ := h.bounded
  exact disk_formal hω hs hf h.hol hb h.zero h.centered h.eqn n n le_rfl

theorem read_linear (s : ℝ) (x y : L1) (r : ℝ) (i : ℤ) :
    read s (r • (x-y)) i = r • (read s x i - read s y i) := by
  change (r • (x i - y i)) / (Wiener.weight s i : ℂ) =
    r • (x i / (Wiener.weight s i : ℂ) - y i / (Wiener.weight s i : ℂ))
  rw [Complex.real_smul,Complex.real_smul,mul_div_assoc,sub_div]

theorem read_cont (s : ℝ) (i : ℤ) : Continuous (fun a : L1 => read s a i) :=
  (lp.lipschitzWith_one_eval (E := fun _ : ℤ => ℂ) 1 i).continuous.div_const _

variable {B v : ℝ} {S : Set ℂ} {g : ℂ → ℂ → L1} {m : ℕ}

theorem line_identity (h : Bidisk g S B) (hω : Irrational ω) (hs : 0 ≤ s)
    (hF : SolutionDisk ω s f F) (hG : SolutionDisk ω s e G)
    (hf : Supported T f) (he : Supported T e)
    {η : ℝ} (hp : 0 < η) (hp' : η ≤ 1)
    (hline : ∀ x : ℝ, 0 < x → x ≤ 1/2 → g (↑(η*x)) x = v • (F x - G x))
    (m : ℕ) (i : ℤ) :
    read s (Fit.diagonal (pairCoeff g) η m) i =
      v • η⁻¹ • (formal ω T f (m+1) (m+1) i - formal ω T e (m+1) (m+1) i) := by
  obtain ⟨A,hA⟩ := hF.bounded
  obtain ⟨D,hD⟩ := hG.bounded
  have ha := h.line (M := max A D) hp hp' hF.hol hG.hol
    (fun z hz => (hA z hz.le).trans (le_max_left _ _))
    (fun z hz => (hD z hz.le).trans (le_max_right _ _)) hF.zero hG.zero hline m
  rw [ha,read_linear,hF.identify hω hs hf,hG.identify hω hs he,mul_comm,mul_smul]

theorem pair_identity {f : Family} {d : Seq} (h : Bidisk g S B)
    (hω : Irrational ω) (hs : 0 ≤ s) (hG : SolutionDisk ω s (f 0) G)
    (hf : ∀ t, Supported T (f t))
    (hline : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ U, SolutionDisk ω s (f η) U ∧
      ∀ x : ℝ, 0 < x → x ≤ 1/2 → g (↑(η*x)) x = v • (U x - G x))
    (hd : Slope (fun t => formal ω T (f t) (m+1) (m+1)) d) (i : ℤ) :
    read s (pairCoeff g m 0) i = v • d i := by
  have ht := ((read_cont s i).comp (Fit.diagonal_continuous (pairCoeff g) m)).tendsto 0
  simp only [Function.comp_def,Fit.diagonal_zero] at ht
  apply tendsto_nhds_unique (ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  apply ((hd.deriv i).tendsto_slope_zero_right.const_smul v).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with η hη hη'
  obtain ⟨U,hU,hg⟩ := hline η hη (le_of_lt hη')
  simpa only [zero_add] using (line_identity h hω hs hU hG (hf η) (hf 0)
    hη (le_of_lt hη') hg m i).symm

end KAM.I.Jet
