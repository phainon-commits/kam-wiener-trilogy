import KAM.III.SharpPath
import KAM.III.SlowBand

/-! Finite weighted Fourier tests through an entire real prefix path. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {I H : ℕ}

theorem test_step (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hL : 0 < L) (ht : t ≤ Shell.small 2 C r)
    (hp : proj L f = f) {z : ℂ} (hz : ‖z‖ = 1)
    {y : ℝ} (hy : ‖f‖+|y| ≤ t)
    {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ g : X, ‖g‖ ≤ t → proj L g = g →
      Bound a (Jet.unpack 0 (column ω r 0 g (cosine L z hz))) M) :
    Bound a (axis ω r 0 (f+y • cosine L z hz)-axis ω r 0 f) (M*|y|) := by
  let H := cosine L z hz
  have hH : proj L H = H := cosine_proj hL z hz
  have hn (b : ℝ) (hb : b ∈ Set.Icc (-|y|) |y|) :
      ‖f + b • H‖ ≤ t := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,show ‖H‖ = 1 from cosine_norm hL z hz,mul_one]
    exact (add_le_add_right (abs_le.mpr hb) _).trans hy
  have he (b : ℝ) : proj L (f + b • H) = f + b • H := by rw [map_add,map_smul,hp,hH]
  let u := fun b : ℝ => axis ω r 0 (f+b • H)
  let v := fun b : ℝ => Jet.unpack 0 (column ω r 0 (f+b • H) H)
  have hd (b : ℝ) (hb : b ∈ Set.Icc (-|y|) |y|) (i : ℤ) :
      HasDerivAt (fun x => u x i) (v b i) b :=
    (readRow 0 i).hasFDerivAt.comp_hasDerivAt b
      (Recovery.shift_deriv (column_derivative reg hw h.data.out hL ((hn b hb).trans ht) (he b) hH))
  simpa only [u,zero_smul,add_zero,H] using test_path ha hd
    (fun b h₀ => hb _ (hn b h₀) (he b))

theorem test_band (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hI : I ≤ H) (ht : t ≤ Shell.small 2 C r) (hf : ‖f‖ ≤ t)
    {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ L : ℕ, I < L → L ≤ H → ∀ g : X, ‖g‖ ≤ t → proj L g = g →
      ∀ (z : ℂ) (hz : ‖z‖ = 1), Bound a (Jet.unpack 0 (column ω r 0 g (cosine L z hz))) M) :
    Bound a (Slow.band ω r 0 f I H) (M*(‖proj H f‖ - ‖proj I f‖)) := by
  have hall (k : ℕ) (hk : I ≤ k) (hk' : k ≤ H) :
      Bound a (Slow.band ω r 0 f I k) (M*(‖proj k f‖ - ‖proj I f‖)) := by
    induction k, hk using Nat.le_induction with
    | base =>
      intro s
      simp [Slow.band]
    | succ k hk ih =>
      obtain ⟨z,hz,he⟩ := increment_formula k f
      have hn : 0 ≤ ‖proj (k+1) f‖ - ‖proj k f‖ := by
        have hh := Wiener.proj_norm k (proj (k+1) f)
        rw [Fit.nested (Nat.le_succ _)] at hh
        exact sub_nonneg.mpr hh
      have hy : ‖proj k f‖ + |‖proj (k+1) f‖ - ‖proj k f‖| ≤ t := by
        rw [abs_of_nonneg hn,add_sub_cancel]
        exact (Wiener.proj_norm _ _).trans hf
      have hs := test_step h reg (Nat.succ_pos k) ht (proj_embed (Nat.le_succ _) f) hz hy ha
        (fun g hgt hge => hb _ (Nat.lt_succ_of_le hk) hk' g hgt hge z hz)
      rw [← he,abs_of_nonneg hn] at hs
      have hu := hs.plus (ih (by omega)) ha
      unfold Slow.band at hu ⊢
      rw [sub_add_sub_cancel] at hu
      exact hu.mono (by exact le_of_eq (by ring))
  exact hall H hI le_rfl

end KAM.III.Sharp
