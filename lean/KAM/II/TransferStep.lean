import KAM.II.ColumnPath

/-! Strip increments for joint arithmetic majorants. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {N : ℕ} {g : X} {z : ℂ}

namespace Transfer

variable {t y : ℝ}

def bandCost (r s : ℝ) :=
  120*(prefixSingleFactor (r-s+r) (1/128))^2 * Real.exp (4*Real.pi)

theorem segment {M : ℝ} (hm : 0 < M)
    (hm' : PrefixMajorant ω L M (r-s+r))
    (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : 0 < L) (hp : proj L f = f) (hz : ‖z‖ = 1)
    (hy : ‖f‖ + |y| ≤ Shell.small τ C r) :
    let v := axis ω r s (f + y • cosine L z hz) - axis ω r s f
    Mem ((1/64:ℝ)/L) v ∧ size ((1/64:ℝ)/L) v ≤
      bandCost r s * M^2 * (L:ℝ)^(-r) * |y| := by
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
    (by linarith [a.weight,a.reg]) (by norm_num : (0:ℝ) < 1/128)
  have hq := strip_path (ρ := (1/64:ℝ)/L)
    (B := bandCost r s * M^2 * (L:ℝ)^(-r)) hd (by
      intro b hb
      obtain ⟨hv,hv'⟩ := column_each h a.irr a.out hL (hn b hb) (he b) hH hi
      refine ⟨hv,(hv'.trans (mul_le_mul_of_nonneg_left (cosine_source r hL z hz)
        (by positivity))).trans_eq ?_⟩
      unfold bandCost
      ring)
  simpa only [u,zero_smul,add_zero,H] using hq


def second : Strip.Seq →ₗ[ℂ] Strip.Seq :=
  (Coeff.diagonal mode).comp (Coeff.diagonal mode)

def third : Strip.Seq →ₗ[ℂ] Strip.Seq :=
  (Coeff.diagonal mode).comp second

def thin (L : ℕ) : ℝ := (1/256:ℝ)/L

theorem increment_moments {u : Strip.Seq} (hL : 0 < L)
    (hu : Mem ((1/64:ℝ)/L) u) :
    (Mem (thin L) (second u) ∧
      size (thin L) (second u) ≤ (256*(L:ℝ))^2 * size ((1/64:ℝ)/L) u) ∧
    (Mem (thin L) (third u) ∧
      size (thin L) (third u) ≤ (256*(L:ℝ))^3 * size ((1/64:ℝ)/L) u) := by
  have ht : 0 < thin L := by unfold thin; positivity
  have he : (thin L)⁻¹ = 256 * (L:ℝ) := by unfold thin; rw [inv_div]; ring
  let σ := (1/64:ℝ)/L
  obtain ⟨h₁,h₁'⟩ := hu.derivative ht
  obtain ⟨h₂,h₂'⟩ := h₁.derivative ht
  obtain ⟨h₃,h₃'⟩ := h₂.derivative ht
  have hp : σ - thin L - thin L - thin L = thin L := by unfold σ thin; ring
  have hb := h₂.restrict (show thin L ≤ σ - thin L - thin L by linarith)
  have hd := h₂'.trans (mul_le_mul_of_nonneg_left h₁' (by positivity))
  have hf := h₃'.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  unfold σ at hp
  rw [he] at hd hf
  rw [hp] at h₃ hf
  exact ⟨⟨hb.1,(hb.2.trans hd).trans_eq (by ring)⟩,
    ⟨h₃,hf.trans_eq (by ring)⟩⟩

end Transfer
end KAM.II
