import KAM.III.PairQuietLatticeGain

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Slow Filter Topology
open Wiener (X proj)

theorem size_lattice_tail {p R B : ℝ} (hp : 1 ≤ p) (U : ℕ)
    (hg : ∀ i : ℤ, p^(0.711:ℝ) ≤ |(i:ℝ)| → p^(4:ℝ) ≤ weight R i)
    {f : Seq} (hf : Mem R f) (hB : size R f ≤ B) :
    size 0 ((latticeTail U ⌊p^(0.711:ℝ)⌋₊).indicator f) ≤ p^(-(4:ℝ))*B := by
  have hu : Mem (0+R) f := by rwa [zero_add]
  have hf₀ := high_cut_tail (A:=4) (ρ:=0) hp hg hu
  have h : (latticeTail U ⌊p^(0.711:ℝ)⌋₊).indicator f =
      (Lattice.multiples U).indicator ({i : ℤ | ⌊p^(0.711:ℝ)⌋₊ < i.natAbs}.indicator f) := by
    funext i
    by_cases hi : (U:ℤ) ∣ i <;> by_cases hj : ⌊p^(0.711:ℝ)⌋₊ < i.natAbs <;>
      simp [latticeTail,Lattice.multiples,Set.indicator,hi,hj]
  rw [h]
  exact ((Flow.restrict_set hf₀.1 _).2.trans hf₀.2).trans
    (mul_le_mul_of_nonneg_left (by simpa only [zero_add] using hB) (by positivity))

theorem quiet_tail_unit {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) :
    p^(-(4:ℝ))*p*x ≤ x := by
  have hp' := zero_lt_one.trans_le hp
  rw [show p^(-(4:ℝ))*p = p^(-(4:ℝ))*p^(1:ℝ) by rw [Real.rpow_one],← Real.rpow_add hp']
  exact mul_le_of_le_one_left hx (Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num))

theorem phase_rows_arithmetic {ω : ℝ} (u : CF.Pair ω) {p : ℝ} (hp : 1 ≤ p)
    (hP : (u.Q:ℝ)=p) (hU : p^(1/2:ℝ) ≤ 2*(u.q:ℝ))
    (hlate : max 2 (2*Real.pi) ≤ p^(0.289:ℝ)) :
    let J := ⌊p^(0.711:ℝ)⌋₊
    (∀ n : ℤ, n.natAbs ≤ J/u.q → |(n:ℝ)| ≤ (u.Q:ℝ)/2) ∧
    (∀ n : ℤ, n.natAbs ≤ J/u.q → 2*Real.pi*|(n:ℝ)*((u.q:ℝ)*ω-u.p)| ≤ 1) ∧
    (Real.pi^2*(J/u.q:ℕ))^2*((2*(J/u.q)+1:ℕ):ℝ) ≤ 20*Real.pi^4*p^2 := by
  let J := ⌊p^(0.711:ℝ)⌋₊
  let a := (J/u.q:ℕ)
  have hp' := zero_lt_one.trans_le hp
  have hπ := Real.pi_pos
  have hQ : 0 < u.q := by exact_mod_cast u.qpos
  have hJ : (J:ℝ) ≤ p^(0.711:ℝ) := Nat.floor_le (by positivity)
  have hJ' : (a:ℝ)*(u.q:ℝ) ≤ J := by
    exact_mod_cast Nat.div_mul_le_self J u.q
  have hA₁ : (a:ℝ) ≤ J := by
    exact_mod_cast (Nat.div_le_self J u.q)
  have hA : (a:ℝ) ≤ 2*p^(0.211:ℝ) := by
    apply le_of_mul_le_mul_right _ u.qpos
    have he : (2*p^(0.211:ℝ))*(u.q:ℝ) = p^(0.211:ℝ)*(2*(u.q:ℝ)) := by ring
    rw [he]
    exact hJ'.trans (hJ.trans ((le_of_eq (by rw [← Real.rpow_add hp']; norm_num)).trans
      (mul_le_mul_of_nonneg_left hU (by positivity))))
  have hn (n : ℤ) (h : n.natAbs ≤ a) : |(n:ℝ)| ≤ (a:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr h
  have h₁ : 2*p^(0.711:ℝ) ≤ p := by
    refine (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hlate) (Real.rpow_nonneg hp'.le (0.711:ℝ))).trans_eq ?_
    rw [← Real.rpow_add hp',show (0.289:ℝ)+0.711=1 by norm_num,Real.rpow_one]
  have h₂ : 2*Real.pi*p^(0.711:ℝ) ≤ p := by
    refine (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlate) (Real.rpow_nonneg hp'.le (0.711:ℝ))).trans_eq ?_
    rw [← Real.rpow_add hp',show (0.289:ℝ)+0.711=1 by norm_num,Real.rpow_one]
  refine ⟨?_,?_,?_⟩
  · intro n h
    rw [hP]
    exact ((hn n h).trans (hA₁.trans hJ)).trans (by linarith only [h₁])
  · intro n h
    rw [abs_mul,← mul_assoc]
    have he := PairError_left u
    rw [hP] at he
    have hh := mul_le_mul ((mul_le_mul_of_nonneg_left (((hn n h).trans hA₁).trans hJ)
      (by positivity)).trans h₂) he.le (abs_nonneg _) hp'.le
    exact hh.trans_eq (by field_simp)
  · change (Real.pi^2*(a:ℝ))^2*((2*a+1:ℕ):ℝ) ≤ _
    push_cast
    have hac : 0 ≤ (a:ℝ) := Nat.cast_nonneg _
    have hpw := Real.one_le_rpow hp (by norm_num : (0.211:ℝ) ≥ 0)
    have ha₀ : 2*(a:ℝ)+1 ≤ 5*p^(0.211:ℝ) := by linarith only [hA,hpw]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hA (sq_nonneg _)) 2)
      ha₀ (by positivity) (by positivity)).trans ?_
    have hEq : (Real.pi^2*(2*p^(0.211:ℝ)))^2*(5*p^(0.211:ℝ)) =
        20*Real.pi^4*p^(0.633:ℝ) := by
      rw [show (0.633:ℝ)=0.211+0.211+0.211 by norm_num,Real.rpow_add hp',Real.rpow_add hp']
      ring
    rw [hEq,← Real.rpow_two p]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)) (by positivity)

end KAM.III.History
