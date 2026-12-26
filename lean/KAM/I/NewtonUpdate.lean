import KAM.I.NewtonDefect
import KAM.I.NewtonCenter

/-! Quantitative analytic inverse update with exact normalization. -/
noncomputable section
namespace KAM.I.Newton
open Strip

def Width (r s : ℝ) := r+s+s+s

def candidate (u v : Strip.Seq) := v + compose u v

variable {r s W Y e ω : ℝ} {F u w v : Strip.Seq}

theorem candidate_size (hr : 0 ≤ r) (hu : Mem (r+s) u) (hd : Mem (r+s) (D u))
    (ha : size (r+s) (D u) ≤ 1) (hv : Mem r v) (hs : size r v ≤ s) :
    Mem r (candidate u v) ∧ size r (candidate u v - u) ≤ 2 * size r v := by
  have hc := (compose_on_ball hr hu hv hs).1
  have hj := (hu.restrict (le_add_of_nonneg_right ((size_nonneg _ _).trans hs))).1
  refine ⟨(hv.add hc).1,?_⟩
  rw [candidate, add_sub_assoc, two_mul]
  exact (hv.add (hc.sub hj).1).2.trans
    (add_le_add_right (displacement hr hu hd ha hv hs) _)

theorem candidate_eval (hr : 0 ≤ r) (hu : Mem (r+s) u)
    (hv : Mem r v) (hs : size r v ≤ s) {z : ℂ} (hz : |z.im| ≤ r) :
    lift (candidate u v) z = lift u (lift v z) := by
  have hc := (compose_on_ball hr hu hv hs).1
  rw [lift, candidate, hv.eval_add hc hz, eval_compose hv
    (hu.restrict (add_le_add_right hs r)).1 hz, ← add_assoc]
  rfl

theorem moved_argument {x c : ℂ} (hx : |x.im| ≤ r) (hc : ‖c‖ ≤ s) :
    |(x-c).im| ≤ r+s := by
  rw [Complex.sub_im]
  exact (abs_sub _ _).trans (add_le_add hx ((Complex.abs_im_le_norm _).trans hc))

def InverseData (r s : ℝ) (u w U : Strip.Seq) : Prop :=
  Mem (Width r s) w ∧ Mem (Width r s) (D w) ∧ size (Width r s) (D w) ≤ 1/2 ∧
    size (Width r s) w ≤ s ∧
    ∃ v, Mem (r+s+s) v ∧ size (r+s+s) v ≤ s ∧ compose w v = v ∧
      U = recenter (candidate u v)

theorem correction (hr : 0 ≤ r) (hs : 0 < s)
    (hu : Mem (Width r s+s+s) u) (hd : Mem (Width r s+s+s) (D u))
    (hn : u 0 = 0) (ha : size (Width r s+s+s) (D u) ≤ 1)
    (hw : Mem (Width r s+s+s) w) (hW : size (Width r s+s+s) w ≤ W)
    (hb : s⁻¹ * W ≤ 1/2)
    (hm : Mem (Width r s+s+s) (translate ω w - w))
    (hY : size (Width r s+s+s) (translate ω w - w) ≤ Y)
    (hbal : ∀ z ∈ tube (Width r s),
      Flux.balance (ω:ℂ) (eval (slope u)) (eval w) z =
        -Flux.defect (ω:ℂ) (eval F) (lift u) z)
    (he : ∀ z ∈ tube (Width r s), ‖Flux.defect (ω:ℂ) (eval F) (lift u) z‖ ≤ e) :
    ∃ U, InverseData r s u w U ∧ U 0 = 0 ∧ Mem r U ∧ Mem r (D U) ∧
      size r (U-u) ≤ 6 * size (Width r s+s+s) w ∧
      size r (D U - D u) ≤ s⁻¹ * (6 * size (Width r s+s+s) w) ∧
      ∀ z ∈ tube r, ‖Flux.defect (ω:ℂ) (eval F) (lift U) z‖ ≤
        2 * (s⁻¹*W) * e + 40 * s⁻¹ * Y^2 := by
  have h₀ : 0 ≤ r+s := by linarith
  have h₂ : 0 ≤ r+s+s := by linarith
  have h₃ : Width r s ≤ Width r s+s+s := by linarith
  have h₄ : r+s+s ≤ Width r s+s+s := by unfold Width; linarith
  have hs₀ : s⁻¹ * size (Width r s+s+s) w ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hW (by positivity)).trans hb
  have hv₀ : 2 * size (Width r s+s+s) w ≤ s := by
    rw [inv_mul_eq_div, div_le_iff₀ hs] at hs₀
    linarith
  have hdw := derivative_cost hw hs
  rw [add_sub_cancel_right] at hdw
  have hw' := hdw.1.restrict (le_add_of_nonneg_right hs.le)
  obtain ⟨v,hv,hv',hfix,hi⟩ := inverse_strip (R := s) h₂ (hw.restrict h₃).1 hw'.1
    ((hw.restrict h₃).2.trans (by linarith)) (hw'.2.trans (hdw.2.trans hs₀))
  have hvb := hv'.trans (hw.restrict h₃).2
  have hvb' : size (r+s+s) v ≤ s := by linarith
  obtain ⟨hc, hc'⟩ := candidate_size (s := s) h₂ (hu.restrict h₃).1 (hd.restrict h₃).1
    ((hd.restrict h₃).2.trans ha) hv hvb'
  let t := candidate u v
  let U := recenter t
  have hc₀ : size (r+s+s) (t-u) ≤ s := hc'.trans (by linarith)
  obtain ⟨hU,hU',ht⟩ := recenter_cost h₀ (hu.restrict h₄).1 (hd.restrict h₄).1
    ((hd.restrict h₄).2.trans ha) hn hc hc₀
  have hinc : size (r+s) (U-u) ≤ 6 * size (Width r s+s+s) w :=
    hU'.trans (by linarith)
  have h₅ : r+s ≤ Width r s+s+s := by linarith
  have hdiff := (hU.sub (hu.restrict h₅).1).1
  have hdu := derivative_cost hU hs
  have hsub := derivative_cost hdiff hs
  rw [add_sub_cancel_right] at hdu hsub
  refine ⟨U, ⟨(hw.restrict h₃).1, hw'.1, hw'.2.trans (hdw.2.trans hs₀),
    (hw.restrict h₃).2.trans (by linarith), v,hv,hvb',hfix,rfl⟩, recenter_zero _, (hU.restrict (le_add_of_nonneg_right hs.le)).1, hdu.1,
    ((hdiff.restrict (le_add_of_nonneg_right hs.le)).2.trans hinc), ?_, ?_⟩
  · have heq : D U - D u = D (U-u) := (map_sub (Coeff.diagonal mode) U u).symm
    rw [heq]
    exact hsub.2.trans (mul_le_mul_of_nonneg_left hinc (by positivity))
  intro z hz
  let x := z - t 0
  have hx : x ∈ tube (r+s) := moved_argument hz (ht.trans hc₀)
  have hx' : |x.im| ≤ r+s+s := (show |x.im| ≤ r+s from hx).trans (by linarith)
  have hφ (q : ℂ) (hq : q = 0 ∨ q = (ω:ℂ) ∨ q = -(ω:ℂ)) :
      lift v (x+q) ∈ tube (Width r s) ∧
      lift v (x+q) - eval w (lift v (x+q)) = x+q := by
    apply hi
    rcases hq with rfl | rfl | rfl <;> simpa using hx'
  have hf := (hi x hx').1
  have hlocal := strip_defect_bound (ρ := Width r s) (σ := s) (φ := lift v)
    hs hu hd ha hw hW hb hm hY hφ (hbal _ hf) (he _ hf)
  have hxU (y : ℂ) (hy : y ∈ tube r) :
      lift U y = (lift u ∘ lift v) (y - t 0) := by
    have hh : |(y-t 0).im| ≤ r+s+s := (moved_argument hy (ht.trans hc₀)).trans (by linarith)
    exact (recenter_eval hc (ht.trans hc₀) y
      ((show |y.im| ≤ r from hy).trans (by linarith))).trans
        (candidate_eval (s := s) h₂ (hu.restrict h₃).1 hv hvb' hh)
  have hz' : z-ω ∈ tube r := by simpa [tube] using hz
  rw [show Flux.defect (ω:ℂ) (eval F) (lift U) z =
      Flux.defect (ω:ℂ) (eval F) (lift u ∘ lift v) x by
    unfold Flux.defect
    rw [hxU _ (shift_tube hz ω), hxU _ hz', hxU _ hz,
      show z + ω - t 0 = x + ω by unfold x; ring,
      show z - ω - t 0 = x - ω by unfold x; ring]]
  exact hlocal

end KAM.I.Newton
