import KAM.I.JetLowerTest

/-! Simultaneous lower bounds for the input and output projection
tails. The degree n+1 uses the arithmetic profile with power n. -/
noncomputable section
namespace KAM.I
open Strip Grid
open Wiener (X proj indices)

namespace Jet

variable {ω r s : ℝ} {n N q : ℕ} {Q : X → X}

theorem unpack_bound (x : X) (s : ℝ) (hq : 0 < q) :
    (q:ℝ)^s * ‖unpack s x q‖ ≤ ‖x‖ := read_lower s x.val hq

theorem out_zero (x : X) (s : ℝ) (hq : N < q) : unpack s (proj N x) q = 0 := by
  change Wiener.coeff _ (proj _ _) _ = _
  rw [Wiener.coeff_proj,if_neg (by simpa using hq)]

theorem Extends.lower_tail (hQ : Extends ω r s (n+1) Q)
    (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ l : ℝ, 0 < l ∧ ∀ N q : ℕ, N < q → ∃ f : X, ‖f‖ ≤ 1 ∧
      l * Envelope.H n (K ω (r-s)) q ≤ ‖Q f‖ ∧
      l * Envelope.H n (K ω (r-s)) q ≤ ‖Q f - Q (proj N f)‖ ∧
      l * Envelope.H n (K ω (r-s)) q ≤ ‖Q f - proj N (Q f)‖ := by
  let j := 2*n+3
  have hj : 0 < j := by unfold j; omega
  let B := r-s-(n:ℝ)
  let t := (j:ℝ)^(-B)/(j:ℝ)^2
  have ht : 0 < t := by unfold t; positivity
  refine ⟨starScale ω n * t,mul_pos (starScale_pos hw n) ht,fun N q hq => ?_⟩
  have hq' : 0 < q := by omega
  have hjq := Nat.mul_pos hj hq'
  have hm : t * Envelope.H n (K ω (r-s)) q ≤ Envelope.H n (K ω (r-s)) (j*q) := by
    rw [H_eq_K,K_kernel]
    apply Coeff.kernelWeight_multiple _ (wave_real ω 1) _ _ _ hj
    rw [← chord_nat]
    exact chord_pos hw (by exact_mod_cast hjq.ne')
  have hscale : q + (2*n+2) ≤ j*q := by
    have hh := Nat.mul_le_mul_left (2*n+2) (show 1 ≤ q by omega)
    rw [Nat.mul_one] at hh
    rw [show j = 2*n+2+1 by rfl,Nat.add_mul,one_mul]
    omega
  let p := j*q-n
  have hp : 1 < p := by unfold p; omega
  have hp' : N < p := by unfold p; omega
  obtain ⟨f,hf,hf',hcut⟩ := hQ.witness hw hr hs hp
    (show j*q = p+n by unfold p; omega) (by unfold p; omega)
  have hd := (mul_le_mul_of_nonneg_left hm (starScale_pos hw n).le).trans hf'
  rw [← mul_assoc] at hd
  refine ⟨f,hf,hd.trans (unpack_bound _ s hjq),?_,?_⟩
  · apply hd.trans
    have hh := unpack_bound (Q f-Q (proj N f)) s hjq
    rw [map_sub,Pi.sub_apply,hcut N hp',sub_zero] at hh
    exact hh
  · apply hd.trans
    have hh := unpack_bound (Q f-proj N (Q f)) s hjq
    rw [map_sub,Pi.sub_apply,out_zero _ _ (show N < j*q by omega),sub_zero] at hh
    exact hh

theorem Extends.bounded_kernel (hQ : Extends ω r s (n+1) Q)
    (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {D : ℝ} (hb : ∀ x, ‖x‖ ≤ 1 → ‖Q x‖ ≤ D) :
    BddAbove (Set.range (Envelope.H n (K ω (r-s)))) := by
  obtain ⟨l,hl,h⟩ := hQ.lower_tail hw hr hs
  refine ⟨D/l,?_⟩
  rintro _ ⟨q,rfl⟩
  rw [le_div_iff₀' hl]
  cases q with
  | zero =>
    simp only [Envelope.H,K_zero,mul_zero]
    exact (norm_nonneg _).trans (hb 0 (by simp))
  | succ q =>
    obtain ⟨f,hf,hh,_⟩ := h 0 (q+1) (by omega)
    exact hh.trans (hb f hf)

end Jet

theorem Shell.coefficient_lower {ω r s : ℝ} {n : ℕ}
    (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {A : Jet.Forms} (he : Jet.Extends ω r s (n+1) (fun x => Grid.diag A x (n+1))) :
    ∃ l : ℝ, 0 < l ∧ ∀ N q : ℕ, N < q → ∃ f : X, ‖f‖ ≤ 1 ∧
      l * Envelope.H n (Strip.K ω (r-s)) q ≤
        ‖Grid.diag A f (n+1) - Grid.diag A (Wiener.proj N f) (n+1)‖ := by
  obtain ⟨l,hl,h⟩ := he.lower_tail hw hr hs
  refine ⟨l,hl,fun N q hq => ?_⟩
  obtain ⟨f,hf,_,hh,_⟩ := h N q hq
  exact ⟨f,hf,hh⟩

end KAM.I
