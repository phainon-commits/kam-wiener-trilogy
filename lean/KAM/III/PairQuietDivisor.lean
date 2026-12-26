import KAM.III.PairQuietReturns

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II

theorem off_lattice_divisor {ω : ℝ} (u : CF.Pair ω) {i : ℤ}
    (hi : ¬(u.q:ℤ) ∣ i) (hB : |(i:ℝ)| ≤ (u.Q:ℝ)/2) :
    1 ≤ (u.q:ℝ)*chord ω i := by
  let m := round ((i:ℝ)*ω)
  let b : ℤ := i*u.p-m*(u.q:ℤ)
  have hDet := pair_integer_det u
  have hb : b ≠ 0 := by
    intro h0
    apply hi
    refine ⟨u.ε*(u.P*i-u.Q*m),?_⟩
    have he : i*u.p=m*(u.q:ℤ) := sub_eq_zero.mp h0
    linear_combination -i*hDet - u.ε*(u.Q:ℤ)*he
  have hb1 : (1:ℝ) ≤ |(b:ℝ)| := by
    rw [← abs_cast]
    exact_mod_cast Int.natAbs_pos.mpr hb
  have hf := PairError_left u
  have happrox :
      |(i:ℝ)*((u.q:ℝ)*ω-u.p)| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul hB hf.le (abs_nonneg _) (by positivity)).trans_eq (by field_simp [u.Qpos.ne'])
  have hsplit : (u.q:ℝ)*residue ω i = (i:ℝ)*((u.q:ℝ)*ω-u.p)+(b:ℝ) := by
    unfold residue b m
    push_cast
    ring
  have hc : |(b:ℝ)| ≤ (u.q:ℝ)*err ω i + 1/2 := by
    have he : (b:ℝ)=(u.q:ℝ)*residue ω i-(i:ℝ)*((u.q:ℝ)*ω-u.p) := by linarith only [hsplit]
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_mul,abs_of_pos u.qpos]; rfl) happrox)
  have hh := mul_le_mul_of_nonneg_left (chord_lower ω i) u.qpos.le
  linarith only [hb1,hc,hh]

theorem lattice_error {ω : ℝ} (u : CF.Pair ω) {n : ℤ} (hn : |(n:ℝ)| ≤ (u.Q:ℝ)/2) :
    err ω (n*(u.q:ℤ)) = |(n:ℝ)| * u.x := by
  have hΔ : |(u.q:ℝ)*ω-u.p| = u.x := by
    have h := congrArg abs u.left
    have he : |(u.ε:ℝ)|=1 := by exact_mod_cast u.sign
    rwa [abs_mul,he,one_mul,abs_of_pos u.xp] at h
  have hm : |(n:ℝ)*((u.q:ℝ)*ω-u.p)| < 1/2 := by
    rw [abs_mul,hΔ]
    have hx : u.x<1/(u.Q:ℝ) := by rw [lt_div_iff₀ u.Qpos,mul_comm]; exact u.x_upper
    apply (mul_le_mul_of_nonneg_right hn u.xp.le).trans_lt
    exact (mul_lt_mul_of_pos_left hx (div_pos u.Qpos (by norm_num))).trans_eq
      (by field_simp [u.Qpos.ne'])
  have hh : round (((n*(u.q:ℤ):ℤ):ℝ)*ω) = n*u.p := by
    apply round_eq_iff.2
    change ((n*u.p:ℤ):ℝ)-1/2 ≤ _ ∧ _ < ((n*u.p:ℤ):ℝ)+1/2
    push_cast
    obtain ⟨ha,hb⟩ := abs_lt.mp hm
    constructor <;> nlinarith only [ha,hb]
  unfold err residue
  rw [hh]
  push_cast
  rw [show (n:ℝ)*(u.q:ℝ)*ω-(n:ℝ)*u.p=(n:ℝ)*((u.q:ℝ)*ω-u.p) by ring,abs_mul,hΔ]

theorem lattice_inverse {ω : ℝ} (u : CF.Pair ω) {n : ℤ} (hn : n ≠ 0)
    (hB : |(n:ℝ)| ≤ (u.Q:ℝ)/2) :
    (chord ω (n*(u.q:ℤ)))⁻¹ ≤ (u.Q:ℝ)/|(n:ℝ)| := by
  have hn₀ : (0:ℝ) < |(n:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have he := chord_lower ω (n*(u.q:ℤ))
  rw [lattice_error u hB] at he
  have hc : 0 < chord ω (n*(u.q:ℤ)) := lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos hn₀ u.xp)) he
  have hu : (u.q:ℝ) ≤ u.Q := Nat.cast_le.mpr u.hQ
  have hx : 1 ≤ 2*(u.Q:ℝ)*u.x := by
    nlinarith only [u.x_lower,mul_le_mul_of_nonneg_right hu u.xp.le]
  rw [inv_le_iff_one_le_mul₀ hc, div_mul_eq_mul_div,one_le_div hn₀]
  have hh := mul_le_mul_of_nonneg_left he u.Qpos.le
  nlinarith only [hh,mul_le_mul_of_nonneg_left hx hn₀.le,hn₀.le]

theorem off_lattice_block_cost {ω : ℝ} (u : CF.Pair ω) (s : Finset ℤ)
    (hs : ∀ i ∈ s, ¬(u.q:ℤ) ∣ i ∧ |(i:ℝ)| ≤ (u.Q:ℝ)/2)
    (hd : ∀ i ∈ s, ∀ j ∈ s, |((i-j:ℤ):ℝ)| < (u.q:ℝ))
    (hQ : (u.q:ℝ) ≤ (u.Q:ℝ)/2) :
    (∑ i ∈ s, ((chord ω i)⁻¹)^2) ≤ 4*((u.q:ℝ)*(2*Real.pi))^2 := by
  refine spaced_chords ω s u.qpos (fun i hi => off_lattice_divisor u (hs i hi).1 (hs i hi).2) ?_
  intro i hi j hj hij
  have hh := hd i hi j hj
  apply off_lattice_divisor u _ (hh.le.trans hQ)
  rintro ⟨d,hd⟩
  have hd₀ : d ≠ 0 := by
    intro he
    rw [he,mul_zero,sub_eq_zero] at hd
    exact hij hd
  have hg : (1:ℝ) ≤ |(d:ℝ)| := by rw [← abs_cast]; exact_mod_cast Int.natAbs_pos.mpr hd₀
  rw [hd,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos u.qpos] at hh
  exact hh.not_ge (le_mul_of_one_le_right u.qpos.le hg)

end KAM.III.History
