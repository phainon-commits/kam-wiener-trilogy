import KAM.II.RenameTrace
import KAM.I.NewtonDescent

noncomputable section
namespace KAM.II
open I I.Strip I.Newton

/-- Lagrange and normalization data for exactly the correction whose
defect and size are controlled by the Newton theorem. -/
structure LagrangeStep (ω r s : ℝ) (F u U : Strip.Seq) : Prop where
  correction : ∃ w₀, FluxData ω (Width r s+s+s+s) F u w₀ ∧
    let w := normalizeWave u w₀
    conv (slope u) w 0 = 0 ∧
    ∀ ζ : ℂ, ‖ζ‖≤2 → ∃ v,
      Mem (Width r s-s/2) v ∧ compose (ζ • w) v=v ∧
      Summable (fun p => size (Width r s-s) (ζ^(p+1) • lagrangeTerm u w p)) ∧
      candidate u v-u = series (fun p => ζ^(p+1) • lagrangeTerm u w p) ∧
      candidate u v 0=u 0 ∧ (ζ=1 → U=candidate u v)

theorem trace_lagrange_step {ω r s e τ γ J : ℝ} {F u U : Strip.Seq}
    (hr : 0 ≤ r) (hs : 0 < s) (hτ : 0 ≤ τ) (hγ : 0 < γ) (hd : dioph ω τ γ)
    (hF : Force F) (h : Approx ω (inputWidth r s) e F u)
    (hJ : Costs ω (inputWidth r s) s J) (hsmall : 1600*J^2*e≤s)
    (ht : Trace ω r s F u U) : LagrangeStep ω r s F u U := by
  obtain ⟨w₀,hflux,hinv,hwBig,hwBound⟩ := trace_wave_bound hr hs hτ hγ hd hF h hJ ht
  obtain ⟨_,_,_,_,v₀,hv₀,hvB,hv₀Fix,hU⟩ := hinv
  let R := Width r s
  let ρ := r+s+s
  let w := normalizeWave u w₀
  have hR : 0 < R := by dsimp [R,Width]; linarith
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρR : ρ ≤ R := by dsimp [ρ,R,Width]; linarith
  have hMR : R ≤ inputWidth r s := by rw [inputWidth_eq]; dsimp [R,Width]; linarith
  have hu := (h.mem.restrict hMR).1
  have hdu := (h.deriv.restrict hMR).1
  have hw₀ := (hwBig.restrict (by linarith : R ≤ R+s+s)).1
  have hw₀B : size R w₀ ≤ s/80 := by
    have hle := (hwBig.restrict (by linarith : R ≤ R+s+s)).2.trans hwBound
    linarith
  have hdw₀ := hwBig.derivative (show 0 < s+s by linarith)
  have hwidth : Width r s+s+s-(s+s)=R := by dsimp [R]; ring
  have hd₀ : Mem R (D w₀) := by simpa only [hwidth] using hdw₀.1
  have hd₀B : size R (D w₀) ≤ 1/160 := by
    rw [hwidth] at hdw₀
    have hh := hdw₀.2.trans (mul_le_mul_of_nonneg_left
      (show size (Width r s+s+s) w₀ ≤ s/80 by linarith) (by positivity : 0 ≤ (s+s)⁻¹))
    exact hh.trans_eq (by field_simp; norm_num)
  have hSlope : size R (slope u) ≤ 2 := by
    have huB := (h.deriv.restrict hMR).2.trans h.small
    have hb := ((unit_mem R).add hdu).2
    rw [unit_size] at hb
    exact hb.trans (by linarith)
  have hw : Mem R w := (normalizeWave_mem hR.le hdu hw₀).1
  have hwB : size R w ≤ s/8 :=
    (normalizeWave_mem hR.le hdu hw₀).2.trans
      ((mul_le_mul (show 1+size R (slope u)≤3 by linarith) hw₀B (size_nonneg _ _) (by norm_num)).trans
        (by linarith))
  have hwD : Mem R (D w) := by dsimp only [w]; rwa [D_normalizeWave]
  have hwDB : size R (D w) ≤ 1/4 := by dsimp only [w]; rw [D_normalizeWave]; exact hd₀B.trans (by norm_num)
  have hwm : conv (slope u) w 0=0 := normalizeWave_mean hR.le hdu hw₀
  refine ⟨⟨w₀,hflux,hwm,?_⟩⟩
  intro ζ hζ
  obtain ⟨v,hv,hvN,hvFix,hsum,hc⟩ := lagrange_inverse_disk hs (by dsimp [R,Width]; linarith)
    hu hdu hw hwD hwB hwDB ζ hζ
  let wζ := ζ • w
  have hwζ : Mem R wζ := (hw.scale ζ).1
  have hwζB : size R wζ ≤ s/4 := by
    have hl := mul_le_mul hζ hwB (size_nonneg _ _) (by norm_num : (0:ℝ)≤2)
    rw [show 2*(s/8)=s/4 by ring] at hl
    exact (hw.scale ζ).2.trans_le hl
  have hdζ : Mem R (D wζ) := by
    change Mem R ((Coeff.diagonal mode) (ζ • w))
    rw [map_smul]
    exact (hwD.scale ζ).1
  have hdζB : size R (D wζ)<1 := by
    change size R ((Coeff.diagonal mode) (ζ • w))<1
    rw [map_smul,(hwD.scale ζ).2]
    exact (mul_le_mul hζ hwDB (size_nonneg _ _) (by norm_num : (0:ℝ)≤2)).trans_lt (by norm_num)
  have hζm : conv (slope u) wζ 0=0 := by
    rw [show wζ=ζ • w from rfl,conv_comm,scale_conv,conv_comm,Pi.smul_apply,hwm,smul_zero]
  have hc₀ : candidate u v 0=u 0 := by
    rw [candidate_mean (show 0 < R-s/2 by linarith) (by linarith) hu hdu hwζ hdζ
      (show size R wζ < R-s/2 by have ht := hwζB; dsimp only [R,Width] at ht ⊢; linarith) hdζB hv
      (show size (R-s/2) v < R-(R-s/2) by linarith) hvFix,hζm,add_zero]
  refine ⟨v,hv,hvFix,hsum,hc,hc₀,?_⟩
  intro hζ1
  subst ζ
  rw [one_smul] at hvN hvFix
  have hRρ : ρ+s=R := rfl
  have hv₀B : size ρ v₀ ≤ size R w₀ := by
    have hbb := (compose_on_ball (w := w₀) hρ.le (by rwa [hRρ]) hv₀ hvB).2
    rw [hv₀Fix] at hbb
    exact hbb
  have hcB : ‖lagrangeCenter u w₀‖≤ρ := by
    have hb := lagrangeCenter_bound hR.le hdu hw₀
    have hh := mul_le_mul hSlope hw₀B (size_nonneg _ _) (by norm_num : (0:ℝ)≤2)
    dsimp [ρ]
    linarith
  rw [hU]
  exact recentered_candidate_eq hρ (show 0 ≤ R-s/2 by linarith) hρR hu hdu h.normalized hw₀ hd₀
    (by dsimp [ρ]; linarith) (hd₀B.trans_lt (by norm_num)) hv₀
    (by rw [← hRρ]; linarith) hv₀Fix hv (by linarith) hvFix hcB

end KAM.II
