import KAM.II.GcdReduceBase

/-! At a multiple, the increase in the gcd is paid by curvature.
Off the lattice, the second unimodular coordinate is a nonzero integer. -/
noncomputable section
namespace KAM.II.GcdReduce
open KAM.I KAM.I.Strip
variable {ω τ γ r s : ℝ} {N k P : ℕ} {u : CF.Pair ω}

theorem gcd_scale (d P l : ℕ) (hd : 0 < d) (hl : 0 < l) :
    Nat.gcd (d*l) P ≤ Nat.gcd d P*l := by
  have ht : Nat.gcd (d*l) P ∣ Nat.gcd (d*l) (P*l) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right P l))
  rw [Nat.gcd_mul_right] at ht
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left P hd) hl) ht

theorem multiple (h : Assumptions ω τ γ r s) (he : u.q ≤ k) (hf : k < u.Q)
    (hd : u.q ∣ k) (P : ℕ) :
    singletonWeight ω r P k ≤ (Nat.gcd u.q P:ℝ)^2*u.W r := by
  have hk := u.hq.trans he
  have hu := he.trans_lt hf
  have hc := u.chord_best hu hk hf
  have hp := chord_pos h.irr (show (u.q:ℤ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt u.hq))
  have hz : (k:ℝ)^2*K ω r k ≤ (u.q:ℝ)^2*K ω r u.q := by
    rw [curvature_identity ω r hk,curvature_identity ω r u.hq]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (hp.le.trans hc)) (inv_anti₀ hp hc) _)
      (Real.rpow_le_rpow_of_nonpos u.qpos (Nat.cast_le.mpr he)
        (by linarith [h.regular,h.tau])) (by positivity) (sq_nonneg _)
  obtain ⟨l,rfl⟩ := hd
  have hl : 0 < l := Nat.pos_of_ne_zero fun e => by simp [e] at hk
  rw [Nat.cast_mul,mul_pow,mul_assoc] at hz
  have hs := (mul_le_mul_iff_right₀ (pow_pos u.qpos 2)).mp hz
  have hg : (Nat.gcd (u.q*l) P : ℝ) ≤ (Nat.gcd u.q P : ℝ)*l := by
    exact_mod_cast gcd_scale u.q P l u.hq hl
  unfold singletonWeight
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2)
    (K_nonneg ..)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs.trans (u.K_le_W hu r)) (sq_nonneg _)

theorem away (he : u.q ≤ k) (hf : k < u.Q) (hd : ¬ u.q ∣ k) :
    1 ≤ k * chord ω k := by
  let z := round ((k:ℝ)*ω)
  let δ := (u.ε:ℝ)*((k:ℝ)*ω-z)
  have hk : 0 < (k:ℝ) := by exact_mod_cast u.hq.trans he
  have hx : |δ| = err ω k := by
    simp only [δ,z,abs_mul,u.esign,one_mul,err,residue,Int.cast_natCast]
  have hu : u.x ≤ err ω k := by
    rw [← u.err_eq (he.trans_lt hf)]
    exact u.err_best (he.trans_lt hf) (u.hq.trans he) hf
  obtain ⟨a,b,_,hb,ha,_⟩ := u.coords k z
  have hn : b ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,zero_mul,add_zero,mul_comm] at ha
    have hi : (k:ℤ) = (u.q:ℤ)*a := by exact_mod_cast ha
    exact hd (by exact_mod_cast (show (u.q:ℤ) ∣ (k:ℤ) from ⟨a,hi⟩))
  have hi : (1:ℝ) ≤ |(b:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |b| from Int.add_one_le_of_lt (abs_pos.mpr hn))
  change (b:ℝ) = k*u.x-u.q*δ at hb
  rw [hb] at hi
  have hh := hi.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos hk,abs_of_pos u.xp,abs_of_pos u.qpos,hx] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hu hk.le,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (err_nonneg ω k),
    mul_le_mul_of_nonneg_left (chord_lower ω k) hk.le]

theorem off_row (he : u.q ≤ k) (hf : k < u.Q) (hd : ¬ u.q ∣ k) (r : ℝ) (P : ℕ) :
    singletonWeight ω r P k ≤ (k:ℝ)^(4-r) := by
  have hk := u.hq.trans he
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hh := away he hf hd
  have hc := pos_of_mul_pos_right (zero_lt_one.trans_le hh) hp.le
  have hi := (inv_le_iff_one_le_mul₀ hc).mpr hh
  have hg : (Nat.gcd k P:ℝ) ≤ k := by exact_mod_cast Nat.gcd_le_left P hk
  unfold singletonWeight
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2)
    (K_nonneg ..)).trans ?_
  rw [curvature_identity ω r hk,show (4:ℝ)-r = 2+(2-r) by ring,
    Real.rpow_add hp,Real.rpow_two]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hi 2)
    (by positivity)

theorem rows (h : Assumptions ω τ γ r s) (P : ℕ) (hk : 0 < k) (hn : k ≤ N) :
    singletonWeight ω r P k ≤ denominatorMaximum h.irr r P N ∨
    singletonWeight ω r P k ≤ (k:ℝ)^(4-r) := by
  obtain ⟨j,he,hf⟩ := CF.bracket h.irr hk
  let u := CF.pair h.irr j
  by_cases hd : u.q ∣ k
  · exact Or.inl ((multiple (u:=u) h he hf hd P).trans (row_le h.irr r P (he.trans hn)))
  exact Or.inr (off_row (u:=u) he hf hd r P)

end KAM.II.GcdReduce
