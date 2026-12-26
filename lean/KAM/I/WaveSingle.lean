import KAM.I.WaveMixing
import KAM.I.JacobiWave
import KAM.I.ShellWiener

/-! Response to one physical wave at a general positive strip width. -/
noncomputable section
namespace KAM.I.Strip

variable {ω A ν L d ρ c C₁ C₂ s : ℝ} {u b : Seq} {p : ℤ}

def wavePrice (A c C₁ C₂ s : ℝ) :=
  Shell.conversion s * (1/(16*(c/3)))^s *
    (6 * mixCost A (c/3) C₁ (packetCost C₁ (Real.exp (2*Real.pi*c)*C₂)))

theorem Band.physical (h : Band ω A ν L (c/3)) (hc : 0 < c)
    (h₁ : 0 < C₁) (_h₂ : 0 < C₂) (hp : L/2 ≤ |(p:ℝ)|) (hq : |(p:ℝ)| ≤ L)
    (hu : Mem (c/L) u) (hd : Mem (c/L) (D u)) (hs : size (c/L) (D u) ≤ 1/16)
    (hs' : size (c/L) (D u) ≤ C₁/ν)
    (hb : Mem (c/L) b) (hb' : size (c/L) b ≤ 2) (hn : 1/2 ≤ ‖b 0‖)
    (hb₀ : size (c/L) (b-unit) ≤ 6*size (c/L) (D u))
    (he : ∀ z : ℂ, |z.im| < c/L → ‖wave p (eval u z)‖ ≤ C₂) :
    let v := JacobiResponse ω u b (carrier p u)
    let M := Real.exp (2*Real.pi*c)*C₂
    Mem (c/3/L) v ∧
      size (c/3/L) v ≤ 6 * mixCost A (c/3) C₁ (packetCost C₁ M) * (Z ω A ν L)^2 := by
  intro v M
  have hL := h.Lpos
  have hρ := div_pos hc hL
  have ha := Newton.mem_slope hd
  have ha' := slope_size hd hs
  obtain ⟨hf,hg,hf',hx,hg',ht⟩ := carrier_physical hL hc hq hu hd hs hs' he
  have hsize := (ha.product hf hρ.le).2.trans
    (mul_le_mul_of_nonneg_right ha' (size_nonneg _ _))
  obtain ⟨hz,hz',hm,hm'⟩ := h.packet ht hp hq h₁ hf hg hf' hx hg' hsize
  have hr : 0 ≤ c/L - c/3/L := by
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) hL.le)
  have herr := hb₀.trans (mul_le_mul_of_nonneg_left hs' (by norm_num))
  obtain ⟨hw,hw'⟩ := h.mixed hr hb hb' hn herr hz
    (inverse_zero true _ _) hz' hm hm'
  rw [show c/L - c/3/L - c/3/L = c/3/L by ring] at hw hw'
  obtain ⟨ha₁,ha₂⟩ := ha.restrict
    (div_le_div_of_nonneg_right (show c/3 ≤ c by linarith) hL.le)
  obtain ⟨hmem,hcost⟩ := centered_bound h.shift.le ha₁ (ha₂.trans ha') hw
  exact ⟨hmem,hcost.trans ((mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ) ≤ 6)).trans_eq
    (by ring))⟩

theorem wavePrice_pos (hA : 0 ≤ A) (hc : 0 < c) (h₁ : 0 < C₁) (h₂ : 0 < C₂)
    (hs : 0 ≤ s) : 0 < wavePrice A c C₁ C₂ s := by
  have hconv := Shell.conversion_pos hs
  have hg := goodUnit_pos hA (show 0 < c/3 by positivity)
  have hb := badUnit_pos A
  unfold wavePrice mixCost waveCost packetCost
  positivity

theorem Band.wave (h : Band ω A ν L (c/3)) (hc : 0 < c)
    (h₁ : 0 < C₁) (h₂ : 0 < C₂) (hs : 0 ≤ s)
    (hp : L/2 ≤ |(p:ℝ)|) (hq : |(p:ℝ)| ≤ L)
    (hu : Mem (c/L) u) (hd : Mem (c/L) (D u)) (hs₁ : size (c/L) (D u) ≤ 1/16)
    (hs₂ : size (c/L) (D u) ≤ C₁/ν)
    (hb : Mem (c/L) b) (hb' : size (c/L) b ≤ 2) (hn : 1/2 ≤ ‖b 0‖)
    (hb₀ : size (c/L) (b-unit) ≤ 6*size (c/L) (D u))
    (he : ∀ z : ℂ, |z.im| < c/L → ‖wave p (eval u z)‖ ≤ C₂) :
    let v := JacobiResponse ω u b (carrier p u)
    Wiener.Mem (Wiener.weight s) v ∧
      Wiener.size (Wiener.weight s) v ≤ wavePrice A c C₁ C₂ s * L^(s+A) * phi ω A ν := by
  intro v
  have hl := h.Lpos
  have hd' : 0 < 1/(16*(c/3)) := by positivity
  obtain ⟨hm,hw⟩ := h.physical hc h₁ h₂ hp hq hu hd hs₁ hs₂ hb hb' hn hb₀ he
  have he' : Shell.radius (1/(16*(c/3))*L) = c/3/L := by
    unfold Shell.radius
    field_simp
  have hm' : Mem (Shell.radius (1/(16*(c/3))*L)) v := he'.symm ▸ hm
  obtain ⟨hmem,hsize⟩ := Shell.poly_weight hs (mul_pos hd' hl) hm' (JacobiResponse_zero _ _ _ _)
  rw [he'] at hsize
  have hp' := Shell.conversion_pos hs
  refine ⟨hmem,hsize.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_)⟩
  rw [wavePrice,Real.mul_rpow hd'.le hl.le,Real.rpow_add hl,Z,mul_pow,
    rpow_half_sq hl.le,Real.sq_sqrt (phi_pos h.irr h.bdd _).le]
  ring

end KAM.I.Strip
