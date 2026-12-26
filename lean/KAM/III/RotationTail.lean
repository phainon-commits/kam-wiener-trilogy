import KAM.III.RotationPrefix
import KAM.III.RotationLog
import KAM.III.PairPrevious

/-! Logarithmic slope tails across genuine finite prefixes. Each path adds
one real Fourier pair, so its mass is exactly the increase of the weighted norm. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)

def logTailConstant (A : ℝ) : ℝ := 200000 * (120*A^2*Real.exp (4*Real.pi))

private theorem segment {ω C : ℝ} (hw : Irrational ω) (h : Shell.Regime ω 2 1 C r)
    {L : ℕ} (hL : 0 < L) {f : X} (hf : proj L f = f) {z : ℂ} (hz : ‖z‖ = 1)
    {m J : ℝ} (hm : ‖f‖ + |m| ≤ Shell.small 2 C r)
    (hc : SingleCost ω ((1/128:ℝ)/L) J) :
    let w := axis ω r 0 (f + m • cosine L z hz) - axis ω r 0 f
    Mem ((1/64:ℝ)/L) w ∧ size ((1/64:ℝ)/L) w ≤
      (120*J^2*Real.exp (4*Real.pi))*(L:ℝ)^(-r)*|m| := by
  let H := cosine L z hz
  let u := fun y : ℝ => axis ω r 0 (f+y • H)
  let v := fun y : ℝ => Jet.unpack 0 (column ω r 0 (f+y • H) H)
  have hH := cosine_proj hL z hz
  have hn (y : ℝ) (hy : y ∈ Set.Icc (-|m|) |m|) : ‖f+y • H‖ ≤ Shell.small 2 C r := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,show ‖H‖ = 1 from cosine_norm hL z hz,mul_one]
    exact (add_le_add_right (abs_le.mpr hy) _).trans hm
  have hp (y : ℝ) : proj L (f+y • H) = f+y • H := by rw [map_add,map_smul,hf,hH]
  have hd (y : ℝ) (hy : y ∈ Set.Icc (-|m|) |m|) (i : ℤ) :
      HasDerivAt (fun x => u x i) (v y i) y :=
    (readRow 0 i).hasFDerivAt.comp_hasDerivAt y
      (Recovery.shift_deriv (column_derivative h hw le_rfl hL (hn y hy) (hp y) hH))
  have hs := strip_path (ρ := (1/64:ℝ)/L)
    (B := (120*J^2*Real.exp (4*Real.pi))*(L:ℝ)^(-r)) hd (by
      intro y hy
      obtain ⟨hv,hv'⟩ := column_each h hw le_rfl hL (hn y hy) (hp y) hH hc
      refine ⟨hv,(hv'.trans (mul_le_mul_of_nonneg_left (cosine_source r hL z hz)
        (by positivity))).trans_eq (by ring)⟩)
  simpa only [u,zero_smul,add_zero,H] using hs

def axisPrefix (ω : ℝ) (f : X) (L : ℕ) : Strip.Seq := axis ω r 0 (proj L f)

private theorem prefixLogStep {ω C A : ℝ}
    (hw : Irrational ω) (h : Shell.Regime ω 2 1 C r) {f : X}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (j : ℕ)
    (hc : SingleCost ω ((1/128:ℝ)/(j+1:ℕ)) (A*(j+1:ℕ))) (x : ℝ) :
    let m := ‖proj (j+1) f‖ - ‖proj j f‖
    |logSlope (axisPrefix ω f (j+1)) x-logSlope (axisPrefix ω f j) x| ≤
      logTailConstant A * ((j+1:ℕ):ℝ)^(3-r) * m ∧
    |logCurvature (axisPrefix ω f (j+1)) x-logCurvature (axisPrefix ω f j) x| ≤
      logTailConstant A * ((j+1:ℕ):ℝ)^(4-r) * m := by
  dsimp only
  let L := j+1
  let m := ‖proj L f‖ - ‖proj j f‖
  have hL : 0 < L := Nat.succ_pos j
  have hm : 0 ≤ m := by
    have hh := Wiener.proj_norm j (proj L f)
    rw [Fit.nested (Nat.le_succ _)] at hh
    exact sub_nonneg.mpr hh
  obtain ⟨z,hz,he⟩ := increment_formula j f
  have hb : ‖proj j f‖ + |m| ≤ Shell.small 2 C r := by
    rw [abs_of_nonneg hm]
    dsimp [m]
    rw [add_sub_cancel]
    exact (Wiener.proj_norm _ _).trans hf
  have hs := segment hw h hL (proj_embed (Nat.le_succ j) f) hz hb hc
  dsimp only at hs
  rw [← he,abs_of_nonneg hm] at hs
  have h₁ := (finite_prefix h hw le_rfl hL ((Wiener.proj_norm _ _).trans hf)
    (proj_embed (le_refl L) f)).1
  have h₂ := (finite_prefix h hw le_rfl hL ((Wiener.proj_norm _ _).trans hf)
    (proj_embed (Nat.le_succ j) f)).1
  have ht := logSlope_increment hL h₁ h₂ hs.1 hs.2 x
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have he₃ : (L:ℝ)^(3-r) = (L:ℝ)^3*(L:ℝ)^(-r) := by
    rw [sub_eq_add_neg,Real.rpow_add hL0]
    norm_num [Real.rpow_natCast]
  have he₄ : (L:ℝ)^(4-r) = (L:ℝ)^4*(L:ℝ)^(-r) := by
    rw [sub_eq_add_neg,Real.rpow_add hL0]
    norm_num [Real.rpow_natCast]
  change _ ≤ logTailConstant A * (L:ℝ)^(3-r)*m ∧
    _ ≤ logTailConstant A * (L:ℝ)^(4-r)*m
  rw [he₃,he₄]
  unfold logTailConstant
  have he₁ : 512*(L:ℝ)*(120*(A*(L:ℝ))^2*Real.exp (4*Real.pi)* (L:ℝ)^(-r)*m) =
      512*(120*A^2*Real.exp (4*Real.pi))*((L:ℝ)^3*(L:ℝ)^(-r))*m := by ring
  have he₂ : (2*256^2+4*32*256)*(L:ℝ)^2*(120*(A*(L:ℝ))^2*Real.exp (4*Real.pi)* (L:ℝ)^(-r)*m) =
      (2*256^2+4*32*256)*(120*A^2*Real.exp (4*Real.pi))*((L:ℝ)^4*(L:ℝ)^(-r))*m := by ring
  exact ⟨ht.1.trans (he₁.trans_le (by gcongr; norm_num)),
    ht.2.trans (he₂.trans_le (by gcongr; norm_num))⟩


def slowInverseConstant : ℝ :=
  prefixSingleFactor 100002 (1/128) * Real.sqrt spacingConstant * (2*4^(49999:ℝ))

theorem SparsePairs.slowInverse {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (j : ℕ) {L : ℕ} (hL : 0 < L)
    (hlow : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ L) (hhigh : (L:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) :
    SingleCost ω ((1/128:ℝ)/L) (slowInverseConstant*L) := by
  let p : ℝ := h.P (j+1)
  let u : ℝ := h.U (j+1)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hu : p ≤ 2*u^2 := by dsimp [p,u]; exact_mod_cast (h.P_bounds (j+1)).2
  have he : p^(1/2:ℝ) ≤ 2*u := by
    have ht : p ≤ (2*u)^2 := by nlinarith [sq_nonneg u]
    have hh := Real.rpow_le_rpow (zero_le_one.trans hp) ht (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← Real.rpow_two (2*u),← Real.rpow_mul (by positivity : 0 ≤ 2*u)] at hh
    norm_num at hh
    exact hh
  have hq : (h.Q j:ℝ) ≤ L := (h.previous_Q j).trans
    ((Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (101/602:ℝ) ≤ 0.27)).trans hlow)
  have hb : (L:ℝ) ≤ 2*p^(0.49999:ℝ) := hhigh.trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hs := slowPrefixMajorant (q := (h.Q j:ℝ)) (C := 1) hw hp he
    (Nat.one_le_cast.mpr hL) hb hq zero_lt_one (by
      intro i hi hiu
      rw [one_mul]
      exact h.below_U j i hi (Nat.cast_lt.mp hiu))
    (by
      intro i hi
      have hh := h.data.divisor (i:ℤ) (by exact_mod_cast (Nat.ne_of_gt hi))
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),Real.rpow_two] at hh
      rw [one_mul]
      exact (inv_le_iff_one_le_mul₀ (chord_pos hw
        (by exact_mod_cast (Nat.ne_of_gt hi) : (i:ℤ) ≠ 0))).2 (by simpa only [chord,mul_comm] using hh))
  have hM : 0 < Real.sqrt spacingConstant * (1 * (2*4^(49999:ℝ)) * (L:ℝ)) :=
    mul_pos (Real.sqrt_pos_of_pos spacingConstant_pos) (by positivity)
  have ht : SingleCost ω ((1/128:ℝ)/L) (prefixSingleFactor 100002 (1/128) *
      (Real.sqrt spacingConstant * (1 * (2*4^(49999:ℝ)) * L))) :=
    hs.singleCost hw (Nat.one_le_cast.mpr hL) hM
    (by norm_num) (by norm_num : (0:ℝ) < 1/128)
  have he' : prefixSingleFactor 100002 (1/128) *
        (Real.sqrt spacingConstant * (1 * (2*4^(49999:ℝ)) * L)) = slowInverseConstant*L := by
    unfold slowInverseConstant
    ring
  rw [he'] at ht
  exact @ht


theorem paper_log_tail {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (hReg : Shell.Regime ω 2 1 C r) (j : ℕ) {R : ℝ} {N H : ℕ}
    (hR : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1)
    (hH : (H:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (x : ℝ) :
    |logSlope (axisPrefix ω f H) x-logSlope (axisPrefix ω f N) x| ≤
      logTailConstant slowInverseConstant * R^(3-r)*‖f‖ ∧
    |logCurvature (axisPrefix ω f H) x-logCurvature (axisPrefix ω f N) x| ≤
      logTailConstant slowInverseConstant * R^(4-r)*‖f‖ := by
  have hR0 : 0 < R := (Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (SparsePairs.den_pos hw _)) _).trans_le hR
  let T := logTailConstant slowInverseConstant
  have hT : 0 ≤ T := by unfold T logTailConstant; positivity
  have ht (n : ℕ) (hn : N ≤ n) (hnH : n ≤ H) :
      |logSlope (axisPrefix ω f n) x-logSlope (axisPrefix ω f N) x| ≤
        T*R^(3-r)*(‖proj n f‖-‖proj N f‖) ∧
      |logCurvature (axisPrefix ω f n) x-logCurvature (axisPrefix ω f N) x| ≤
        T*R^(4-r)*(‖proj n f‖-‖proj N f‖) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have nlt : n ≤ H := (Nat.le_succ _).trans hnH
      obtain ⟨ih₀,ih₁⟩ := ih nlt
      have hl : R ≤ ((n+1:ℕ):ℝ) := by
        rw [Nat.cast_add,Nat.cast_one]
        linarith [show (N:ℝ) ≤ n from Nat.cast_le.mpr hn]
      have hu : ((n+1:ℕ):ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ) :=
        (Nat.cast_le.mpr hnH).trans hH
      have hc : SingleCost ω ((1/128:ℝ)/(n+1:ℕ)) (slowInverseConstant*(n+1:ℕ)) :=
        h.slowInverse j (Nat.succ_pos n) (hR.trans hl) hu
      obtain ⟨he₀,he₁⟩ := prefixLogStep hw hReg hf n hc x
      have hn' : 0 ≤ ‖proj (n+1) f‖-‖proj n f‖ := by
        have hh := Wiener.proj_norm n (proj (n+1) f)
        rw [Fit.nested (Nat.le_succ _)] at hh
        exact sub_nonneg.mpr hh
      have hmono {s : ℝ} (hs : s ≤ 0) :
          T*((n+1:ℕ):ℝ)^s*(‖proj (n+1) f‖-‖proj n f‖) ≤
          T*R^s*(‖proj (n+1) f‖-‖proj n f‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR0 hl hs) hT) hn'
      have hsum {g : ℕ → ℝ} {s : ℝ} (hs : s ≤ 0)
          (hstep : |g (n+1)-g n| ≤ T*((n+1:ℕ):ℝ)^s*(‖proj (n+1) f‖-‖proj n f‖))
          (hprior : |g n-g N| ≤ T*R^s*(‖proj n f‖-‖proj N f‖)) :
          |g (n+1)-g N| ≤ T*R^s*(‖proj (n+1) f‖-‖proj N f‖) :=
        (abs_sub_le _ _ _).trans ((add_le_add (hstep.trans (hmono hs)) hprior).trans_eq (by ring))
      exact ⟨hsum (g := fun n => logSlope (axisPrefix ω f n) x) (by norm_num [r]) he₀ ih₀,
        hsum (g := fun n => logCurvature (axisPrefix ω f n) x) (by norm_num [r]) he₁ ih₁⟩
  obtain ⟨ht₀,ht₁⟩ := ht H hNH le_rfl
  have hm : ‖proj H f‖-‖proj N f‖ ≤ ‖f‖ :=
    (sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)
  exact ⟨ht₀.trans (mul_le_mul_of_nonneg_left hm (by positivity)),
    ht₁.trans (mul_le_mul_of_nonneg_left hm (by positivity))⟩

end KAM.III


