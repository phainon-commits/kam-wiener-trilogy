import KAM.III.PairHistoryDioph

noncomputable section
namespace KAM.III.History
open KAM.I

theorem coeff_det (i : ℕ) :
    ((coeff i).curr:ℤ)*(coeff' i).prev-((coeff i).prev:ℤ)*(coeff' i).curr =
      (-1:ℤ)^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    change (((1*(coeff i).curr+(coeff i).prev:ℕ):ℤ))*(coeff' i).curr -
      ((coeff i).curr:ℤ)*((1*(coeff' i).curr+(coeff' i).prev:ℕ):ℤ) = _
    push_cast
    rw [pow_succ]
    linear_combination -ih

theorem coeff_curr_order (n : ℕ) : (coeff n).prev ≤ (coeff n).curr := by
  induction n with
  | zero => decide
  | succ n ih =>
      change (coeff n).curr ≤ 1*(coeff n).curr+(coeff n).prev
      omega

theorem coeff_curr_le_two (n : ℕ) : (coeff (n+1)).curr ≤ 2*(coeff n).curr := by
  have h := coeff_curr_order n
  change 1*(coeff n).curr+(coeff n).prev ≤ _
  omega

theorem coeff_pow (n : ℕ) : (coeff n).curr ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact (coeff_curr_le_two n).trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by rw [pow_succ,mul_comm]))

theorem slowLength_upper {D : ℕ} (hD : 1 ≤ D) :
    ((coeff (slowLength D)).curr:ℝ) ≤ 2*(D:ℝ)^wordExponent := by
  let n := slowLength D
  have hpos : 1 ≤ n := (slowLength_spec D).1
  cases he : n with
  | zero => omega
  | succ j =>
    have hsm : j < Nat.find (length_available D) := by change j < n; omega
    have hmiss := Nat.find_min (length_available D) hsm
    have hj : ((coeff j).curr:ℝ) ≤ (D:ℝ)^wordExponent := by
      rcases Nat.eq_zero_or_pos j with rfl|hj
      · simp only [coeff,ordinary,Nat.cast_one]
        exact Real.one_le_rpow (Nat.one_le_cast.mpr hD) (by norm_num [wordExponent,mu,dExponent])
      · exact le_of_not_ge (fun hh => hmiss ⟨hj,hh⟩)
    rw [show slowLength D = j+1 from he]
    have hc := coeff_curr_le_two j
    exact (by exact_mod_cast hc : ((coeff (j+1)).curr:ℝ) ≤ 2*(coeff j).curr).trans
      (mul_le_mul_of_nonneg_left hj (by norm_num))

theorem Block.E_bounds (b : Block) :
    (b.D.curr:ℝ)^preExponent/2 ≤ b.E.curr ∧ (b.E.curr:ℝ) ≤ 2*(b.D.curr:ℝ)^preExponent := by
  let D : ℝ := b.D.curr
  have hD : 1 ≤ D := Nat.one_le_cast.mpr (b.D_valid.1.trans_le b.D_valid.2)
  have hD₀ := zero_lt_one.trans_le hD
  have e₀ : 1 ≤ preExponent := by norm_num [preExponent,mu,dExponent]
  have hx : 1 ≤ D^(preExponent-1) := Real.one_le_rpow hD (by linarith)
  have hpow : D^(preExponent-1)*D=D^preExponent := by
    calc
      _ = D^(preExponent-1)*D^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hD₀,sub_add_cancel]
  obtain ⟨hl,hh⟩ := KAM.II.Jump.digit_floor_bounds _ hx
  unfold Block.E advance
  rw [floorDigit_exact (b.D_valid.1.trans_le b.D_valid.2) (by linarith)]
  simp only [Nat.cast_add,Nat.cast_mul]
  change D^preExponent/2 ≤ (⌊D^(preExponent-1)⌋₊:ℝ)*D+b.D.prev ∧
    (⌊D^(preExponent-1)⌋₊:ℝ)*D+b.D.prev ≤ 2*D^preExponent
  have hb : (b.D.prev:ℝ) ≤ D := Nat.cast_le.mpr b.D_valid.2
  have hsmall : D ≤ D^preExponent := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD e₀
  have hlo := mul_le_mul_of_nonneg_right hl hD₀.le
  have hhi := mul_le_mul_of_nonneg_right hh hD₀.le
  rw [div_mul_eq_mul_div,hpow] at hlo
  rw [hpow] at hhi
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b.D.prev]

theorem Block.E_mod (b : Block) : b.E.curr % b.D.curr = b.B.curr % b.D.curr := by
  simp [Block.E,Block.D,advance,Nat.add_mod]

theorem Block.loud_scale (b : Block) (hb : b.loud = true) :
    let m := (coeff b.slow).curr
    let m' := (coeff' b.slow).curr
    let H := (coeff b.slow).prev
    let H' := (coeff' b.slow).prev
    b.U.curr=m*b.E.curr+m'*b.D.curr ∧
    b.U.prev=H*b.E.curr+H'*b.D.curr ∧
    m'≤m ∧ 1≤b.slow ∧
    (b.D.curr:ℝ)^wordExponent ≤ m ∧ (m:ℝ) ≤ 2*(b.D.curr:ℝ)^wordExponent ∧
    (b.D.curr:ℝ)^(1/dExponent)/2 ≤ b.U.curr ∧
    (b.U.curr:ℝ) ≤ 6*(b.D.curr:ℝ)^(1/dExponent) := by
  dsimp
  have hs : b.slow = slowLength b.D.curr := by simp [Block.slow,hb]
  have hpos : 1 ≤ b.slow := by rw [hs]; exact (slowLength_spec _).1
  have hform := ordinary_formula b.E b.slow
  have hform' :
      b.U.curr = (coeff b.slow).curr*b.E.curr+(coeff' b.slow).curr*b.D.curr ∧
      b.U.prev = (coeff b.slow).prev*b.E.curr+(coeff' b.slow).prev*b.D.curr := by
    have he : b.E.prev=b.D.curr := rfl
    simpa only [Block.U,hb,if_true,he] using hform
  have hm' := ((coeff_order b.slow).resolve_right (by omega)).1
  have hD : 1 ≤ b.D.curr := b.D_valid.1.trans_le b.D_valid.2
  have hDp : (0:ℝ) < b.D.curr := Nat.cast_pos.mpr hD
  have hmlo : (b.D.curr:ℝ)^wordExponent ≤ (coeff b.slow).curr := by
    rw [hs]; exact (slowLength_spec _).2
  have hmhi : ((coeff b.slow).curr:ℝ) ≤ 2*(b.D.curr:ℝ)^wordExponent := by
    rw [hs]; exact slowLength_upper hD
  have hpp : preExponent+wordExponent = 1/dExponent := by norm_num [preExponent,wordExponent,mu,dExponent]
  have hDhi : (b.D.curr:ℝ) ≤ (b.D.curr:ℝ)^preExponent := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr hD) (by norm_num [preExponent,mu,dExponent] : (1:ℝ)≤preExponent)
  obtain ⟨hElo,hEhi⟩ := b.E_bounds
  refine ⟨hform'.1,hform'.2,hm',hpos,hmlo,hmhi,?_ ,?_⟩
  · rw [hform'.1,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,← hpp,Real.rpow_add hDp]
    have he := mul_le_mul hElo hmlo (by positivity) (by positivity)
    nlinarith only [he, mul_nonneg (Nat.cast_nonneg (α := ℝ) (coeff' b.slow).curr) hDp.le]
  · rw [hform'.1,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,← hpp,Real.rpow_add hDp]
    have he := mul_le_mul hmhi hEhi (by positivity) (by positivity)
    have hm'' := (Nat.cast_le.mpr hm' : ((coeff' b.slow).curr:ℝ) ≤ (coeff b.slow).curr).trans hmhi
    have hf := mul_le_mul hm'' hDhi hDp.le (by positivity)
    nlinarith only [he,hf]

end KAM.III.History
