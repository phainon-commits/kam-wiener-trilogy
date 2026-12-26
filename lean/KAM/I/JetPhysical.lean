import KAM.I.JetWiener
import KAM.I.JetResidual
import KAM.I.JetCurve

/-! Realization in the actual force and response spaces. The index zero
of the sequence of homogeneous polynomials denotes the constant term. -/
noncomputable section
namespace KAM.I.Jet
open Strip Grid
open Wiener (X)

def Pair (ω r s : ℝ) (f u : X) : Prop := Admissible ω (unpack r f) (unpack s u)

variable {ω r s : ℝ} {T : Finset ℤ} {f : X} {p : ℕ → X} {n : ℕ}

theorem lift_control {a : Coeffs} (h0 : a 0 = 0)
    (ha : ∀ j, j ≤ n → Mem 3 (a j)) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℝ, 0 < z → z ≤ 1 → z ≤ R →
      let u := horner (n+1) a z
      Mem 2 u ∧ size 2 u ≤ 1 ∧ Mem 2 (Coeff.diagonal mode u) ∧
        size 2 (Coeff.diagonal mode u) ≤ 1/2 := by
  have h := horner_expansion (a := a) (n := n+1) (fun j hj => ha j (Nat.le_of_lt_succ hj))
  obtain ⟨C,hC,hb⟩ := h.head h0
  refine ⟨(1/2)/C,by positivity,?_⟩
  intro z hz h1 hr u
  have hm : Mem 3 u := h.mem hz h1
  have he : size 3 u ≤ 1/2 := (hb z hz h1).trans ((le_div_iff₀ hC).mp hr)
  obtain ⟨h₁,h₂⟩ := hm.restrict (show (2:ℝ) ≤ 3 by norm_num)
  obtain ⟨h₃,h₄⟩ := hm.derivative (show (0:ℝ)<1 by norm_num)
  norm_num at h₃ h₄
  exact ⟨h₁,by linarith,h₃,h₄.trans he⟩

theorem physical_curve (hr : 0 ≤ r) (hf : Supported T (unpack r f))
    (ha : ∀ j, j ≤ n → Mem 3 (unpack s (p j)))
    (h : Recurrence ω T (unpack r f) n (fun j => unpack s (p j))) :
    Curve n (Pair ω r s) f p := by
  let a := fun j => unpack s (p j)
  obtain ⟨R,hR,hct⟩ := lift_control h.zero ha
  obtain ⟨G,⟨B,hB⟩,hG⟩ := composition_factor (by norm_num : (0:ℝ) ≤ 2)
    h.zero (fun j hj => ((ha j hj).restrict (by norm_num : (2:ℝ) ≤ 3)).1) hf
  refine ⟨loss r * max 1 B,min 1 R,mul_pos (loss_pos hr) (lt_of_lt_of_le one_pos (le_max_left _ _)),
    by positivity,?_⟩
  intro z hz hr'
  obtain ⟨h1,hzR⟩ := le_min_iff.mp hr'
  let u := horner (n+1) a z
  let y := row (n+1) p z
  have hyo : unpack s y = u := by rw [show u = _ from horner_sum (n+1) a z]; exact unpack_row _ _ _ _
  have huy := unpack_real s y
  rw [hyo] at huy
  obtain ⟨hu,hs,hd,hb⟩ := hct z hz h1 hzR
  obtain ⟨v,hv,hv',hrv,hiv,hpair⟩ := realize ω hu hs hd hb huy.2 huy.1
  let F := compose (delta ω u) v
  obtain ⟨x,hx⟩ := pack_real hr hpair.1 hpair.2.2.1 hpair.2.2.2.2.1
  refine ⟨x,?_,?_⟩
  · change Admissible ω (unpack r x) (unpack s y)
    rw [hx,hyo]
    exact hpair
  obtain ⟨hm,hmb⟩ := hB z hz h1
  obtain ⟨c,hc⟩ := h.equation z
  have he := hG z hz h1
  rw [← sub_eq_iff_eq_add.mpr he] at hc
  have ht := transport hu hv hv' huy.2 hrv hiv hf hm hc
  have hm' : Mem (1+(1:ℝ)) (G z) := by norm_num; exact hm
  obtain ⟨hp,hp'⟩ := compose_on_ball zero_le_one hm' hv hv'
  have hzero : (F-(z:ℂ) • unpack r f) 0 = 0 := by
    have hF : F 0 = 0 := hpair.2.2.2.2.1
    simp [hF,(unpack_real r f).1]
  obtain ⟨hw,hw'⟩ := defect_bound hzero hp ht
  have hsub : unpack r (x-z • f) = F-(z:ℂ) • unpack r f := by
    rw [map_sub,map_smul,hx]
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rfl
  rw [unpack_norm r,hsub]
  apply (analytic_weight hr hw).2.trans
  rw [norm_mul,norm_neg,norm_pow,norm_z hz] at hw'
  rw [show (1:ℝ)+1 = 2 by norm_num] at hp'
  calc
    _ ≤ loss r * (z*z^n*max 1 B) := mul_le_mul_of_nonneg_left
      (hw'.trans (mul_le_mul_of_nonneg_left (hp'.trans (hmb.trans (le_max_right _ _)))
        (by positivity))) (loss_pos hr).le
    _ = _ := by ring

theorem necessity (hn : 1 ≤ n) (hr : 0 ≤ r) {P : X → X}
    {A : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => X) X}
    (hp : ∀ x, P x = ∑ j ∈ Finset.range (n+1), A j (fun _ => x))
    (hpeano : Peano n (Pair ω r s) P)
    (hne : f ≠ 0) (hf : Supported T (unpack r f))
    (ha : ∀ j, j ≤ n → Mem 3 (unpack s (p j)))
    (h : Recurrence ω T (unpack r f) n (fun j => unpack s (p j))) :
    ∀ j, j ≤ n → p j = diag A f j :=
  identify hn hp hpeano hne (physical_curve hr hf ha h)

end KAM.I.Jet
