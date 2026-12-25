import KAM.I.GridRay
import KAM.I.GridWeight

/-! Interfaces to a zero-extended kernel and a normalized real power series. -/
namespace KAM.I.Grid
open Filter

theorem weight_eq_iSup (m : ℕ) {K : ℕ → ℝ} {B t : ℝ}
    (hK : ∀ q, 0 < q → 0 < K q ∧ K q ≤ B) (hz : K 0 = 0) (ht : 0 < t) :
    weight m K t = ⨆ q : ℕ, K q * min 1 (t*q)^m := by
  have hall : ∀ q : ℕ, K q * min 1 (t*q)^m ≤ weight m K t := by
    intro q
    rcases Nat.eq_zero_or_pos q with rfl|hq
    · rw [hz,zero_mul]
      exact (weight_pos m hK ht).le
    · exact le_csSup (weight_bdd hK ht) ⟨q,hq,rfl⟩
  apply le_antisymm _ (ciSup_le hall)
  apply csSup_le (show (weightSet m K t).Nonempty from ⟨_,1,one_pos,rfl⟩)
  rintro _ ⟨q,_,rfl⟩
  apply le_ciSup _ q
  refine ⟨weight m K t,?_⟩
  rintro _ ⟨i,rfl⟩
  exact hall i

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Any locally convergent ray series with geometric coefficient control and
a nonzero coefficient at m+1 supplies the small-frequency test. -/
theorem ray_of_series {m : ℕ} {F : X → Y} {a : X} {u B : ℝ}
    (c : ℕ → Y) (hu : 0 < u) (hb : 0 < B) (hc : ∀ i, ‖c i‖ ≤ B)
    (hn : c (m+1) ≠ 0)
    (hl : ∀ z : ℝ, 0 ≤ z → u*z ≤ 1/2 →
      Tendsto (fun n => row (m+1+(n+1)) c (u*z)) atTop (nhds (F (z • a)))) :
    Nonempty (RayData m F a) := by
  refine ⟨⟨fun i => u^i • c i, u^(m+1) • c (m+1), smul_ne_zero (by positivity) hn, ?_⟩⟩
  intro ε he
  refine ⟨min ((1/2)/u) (ε/(u^(m+1)*u*(2*B))), by positivity, ?_⟩
  intro z hz hz'
  have hx : u*z ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hu).mp (hz'.trans (min_le_left _ _))
  have hy := (le_div_iff₀ (by positivity : 0 < u^(m+1)*u*(2*B))).mp
    (hz'.trans (min_le_right _ _))
  have hs : ∀ j : ℕ, z^j • (u^j • c j) = (u*z)^j • c j := by
    intro j
    rw [smul_smul, mul_pow, mul_comm]
  have hf : row (m+1) (fun i => u^i • c i) z = row (m+1) c (u*z) := by
    simp only [row, hs]
  rw [hf, hs]
  apply le_of_tendsto ((hl z hz hx).sub_const _).norm
  refine Eventually.of_forall ?_
  intro n
  rw [row_split, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have htail := row_err (show |u*z| ≤ 1/2 by
    rw [abs_of_nonneg (by positivity)]; exact hx)
    (a := fun i => c (m+1+i)) (fun i => hc _) n
  rw [Nat.add_zero, abs_of_nonneg (by positivity : 0 ≤ u*z)] at htail
  apply (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ (u*z)^(m+1))).trans
  rw [mul_pow]
  exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_right hy
    (show 0 ≤ z^(m+1) by positivity))

end KAM.I.Grid
