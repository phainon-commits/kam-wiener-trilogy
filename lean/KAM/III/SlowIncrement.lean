import KAM.II.TransferPrefix

/-! Strip increments for joint arithmetic majorants. -/
noncomputable section
namespace KAM.III.Slow
open KAM.II KAM.II.Transfer
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {N : ℕ} {g : X} {z : ℂ}



variable {t y : ℝ}

def cost (b : ℝ) :=
  120*(prefixSingleFactor b (1/128))^2 * Real.exp (4*Real.pi)

theorem segment {M b : ℝ} (hb : 0 ≤ b) (hm : 0 < M)
    (hm' : PrefixMajorant ω L M b)
    (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : 0 < L) (hp : proj L f = f) (hz : ‖z‖ = 1)
    (hy : ‖f‖ + |y| ≤ Shell.small τ C r) :
    let v := axis ω r s (f + y • cosine L z hz) - axis ω r s f
    Mem ((1/64:ℝ)/L) v ∧ size ((1/64:ℝ)/L) v ≤
      cost b * M^2 * (L:ℝ)^(-r) * |y| := by
  let H := cosine L z hz
  have hH : proj L H = H := cosine_proj hL z hz
  have hn (b : ℝ) (hb : b ∈ Set.Icc (-|y|) |y|) :
      ‖f + b • H‖ ≤ Shell.small τ C r := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,show ‖H‖ = 1 from cosine_norm hL z hz,mul_one]
    exact (add_le_add_right (abs_le.mpr hb) _).trans hy
  have he (b : ℝ) : proj L (f + b • H) = f + b • H := by rw [map_add,map_smul,hp,hH]
  let u := fun b : ℝ => axis ω r s (f+b • H)
  let v := fun b : ℝ => Jet.unpack s (column ω r s (f+b • H) H)
  have hd (b : ℝ) (hb : b ∈ Set.Icc (-|y|) |y|) (i : ℤ) :
      HasDerivAt (fun x => u x i) (v b i) b :=
    (readRow s i).hasFDerivAt.comp_hasDerivAt b
      (Recovery.shift_deriv (column_derivative h a.irr a.out hL (hn b hb) (he b) hH))
  have hi : SingleCost ω _ _ := hm'.singleCost a.irr (Nat.one_le_cast.mpr hL) hm
    hb (by norm_num : (0:ℝ) < 1/128)
  have hq := strip_path (ρ := (1/64:ℝ)/L)
    (B := cost b * M^2 * (L:ℝ)^(-r)) hd (by
      intro b hb
      obtain ⟨hv,hv'⟩ := column_each h a.irr a.out hL (hn b hb) (he b) hH hi
      refine ⟨hv,(hv'.trans (mul_le_mul_of_nonneg_left (cosine_source r hL z hz)
        (by positivity))).trans_eq ?_⟩
      unfold cost
      ring)
  simpa only [u,zero_smul,add_zero,H] using hq


def jet : ℕ → Strip.Seq →ₗ[ℂ] Strip.Seq
  | 0 => LinearMap.id
  | d+1 => (Coeff.diagonal mode).comp (jet d)

def width (L : ℕ) := (1/512:ℝ)/L

theorem increment_moment {u : Strip.Seq} (hL : 0 < L)
    (hu : Mem ((1/64:ℝ)/L) u) {d : ℕ} (hd : d ≤ 7) :
    Mem (width L) (jet d u) ∧
      size (width L) (jet d u) ≤ (512*(L:ℝ))^d * size ((1/64:ℝ)/L) u := by
  have ht : 0 < width L := by unfold width; positivity
  have he : (width L)⁻¹ = 512 * (L:ℝ) := by unfold width; rw [inv_div]; ring
  let σ := (1/64:ℝ)/L
  have h (n : ℕ) : Mem (σ - n*width L) (jet n u) ∧
      size (σ - n*width L) (jet n u) ≤ (512*(L:ℝ))^n * size σ u := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,sub_zero,pow_zero,one_mul]
      exact ⟨hu,le_rfl⟩
    | succ n ih =>
      obtain ⟨ha,hb⟩ := ih.1.derivative ht
      have hc := hb.trans (mul_le_mul_of_nonneg_left ih.2 (by positivity))
      rw [he] at hc
      rw [Nat.cast_succ,show σ - (n+1:ℝ)*width L = σ - n*width L - width L by ring]
      exact ⟨ha,hc.trans_eq (by ring)⟩
  have hb : width L ≤ σ - d*width L := by
    rw [show σ = 8 * width L by unfold σ width; ring]
    have hd' : (d:ℝ) ≤ 7 := by exact_mod_cast hd
    linarith [mul_le_mul_of_nonneg_right hd' ht.le]
  obtain ⟨ha,hc⟩ := (h d).1.restrict hb
  exact ⟨ha,hc.trans (h d).2⟩

end KAM.III.Slow
