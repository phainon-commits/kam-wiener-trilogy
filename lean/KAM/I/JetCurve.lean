import KAM.I.JetIdentify

/-! A jet on a punctured collection of admissible input-output pairs. -/
namespace KAM.I.Jet
open Grid
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Peano (n : ℕ) (R : X → Y → Prop) (P : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ f y, R f y → 0 < ‖f‖ → ‖f‖ ≤ d →
    ‖y-P f‖ ≤ ε*‖f‖^n

def Curve (n : ℕ) (R : X → Y → Prop) (f : X) (a : ℕ → Y) : Prop :=
  ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ z : ℝ, 0 < z → z ≤ r →
    ∃ g, R g (row (n+1) a z) ∧ ‖g-z • f‖ ≤ K*z^(n+1)

theorem curve_norm {n : ℕ} (hn : 1 ≤ n) {z K : ℝ} {g f : X}
    (hz : 0 < z) (hz' : z ≤ 1) (hK : 0 < K)
    (he : ‖g-z • f‖ ≤ K*z^(n+1)) (hs : K*z ≤ ‖f‖/2) :
    z*(‖f‖/2) ≤ ‖g‖ ∧ ‖g‖ ≤ z*(2*‖f‖) := by
  have hpow : z^(n+1) ≤ z^2 := pow_le_pow_of_le_one hz.le hz' (by omega)
  have h := (he.trans (mul_le_mul_of_nonneg_left hpow hK.le))
  have h₁ := norm_sub_norm_le g (z • f)
  have h₂ := norm_sub_norm_le (z • f) g
  rw [norm_smul,Real.norm_of_nonneg hz.le] at h₁
  rw [norm_smul,Real.norm_of_nonneg hz.le,norm_sub_rev] at h₂
  constructor <;> linarith [mul_le_mul_of_nonneg_left hs hz.le,mul_nonneg hz.le (norm_nonneg f)]

theorem identify {n : ℕ} (hn : 1 ≤ n) {R : X → Y → Prop} {P : X → Y}
    {A : (d : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin d => X) Y}
    (hp : ∀ x, P x = ∑ d ∈ Finset.range (n+1), A d (fun _ => x))
    (h : Peano n R P) {f : X} (hf : f ≠ 0) {a : ℕ → Y} (ha : Curve n R f a) :
    ∀ j, j ≤ n → a j = diag A f j := by
  have hfn := norm_pos_iff.mpr hf
  obtain ⟨K,r,hK,hr,he⟩ := ha
  obtain ⟨D,hD,hd⟩ := polynomial_lip (P := P) (n := n) ⟨A,hp⟩
  suffices hc : ∀ j, j ≤ n → (fun i => a i - diag A f i) j = 0 from
    fun j hj => sub_eq_zero.mp (hc j hj)
  apply row_unique
  intro ε hε
  let B := 2*‖f‖
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨d,hδ,hfit⟩ := h (ε/2/B^n) (by positivity)
  refine ⟨min r (min 1 (min (‖f‖/2/K) (min (min d 1/B) (ε/2/(D*K))))), by positivity,?_⟩
  intro z hz hz'
  simp only [le_min_iff] at hz'
  obtain ⟨hzr,hz1,hzk,hzb,hze⟩ := hz'
  obtain ⟨g,hg,hg'⟩ := he z hz hzr
  obtain ⟨hg0,hg1⟩ := curve_norm hn hz hz1 hK hg'
    (by rw [mul_comm]; exact (le_div_iff₀ hK).mp hzk)
  have hzB := (le_div_iff₀ hb).mp hzb
  have hgd : ‖g‖ ≤ min d 1 := hg1.trans hzB
  have hzf : ‖z • f‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg hz.le]
    exact (mul_le_mul_of_nonneg_left (show ‖f‖ ≤ B by unfold B; linarith) hz.le).trans
      (hzB.trans (min_le_right _ _))
  have hmain : ‖row (n+1) a z - P g‖ ≤ ε/2*z^n := by
    apply (hfit _ _ hg (lt_of_lt_of_le (by positivity) hg0) (hgd.trans (min_le_left _ _))).trans
    calc
      _ ≤ ε/2/B^n*(z*B)^n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hg1 _) (by positivity)
      _ = _ := by rw [mul_pow z B]; field_simp
  have htail : ‖P g-P (z • f)‖ ≤ ε/2*z^n := by
    apply (hd g _ (hgd.trans (min_le_right _ _)) hzf).trans
    apply (mul_le_mul_of_nonneg_left hg' hD.le).trans
    rw [show D*(K*z^(n+1))=z*(D*K)*z^n by ring]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (mul_pos hD hK)).mp hze) (by positivity)
  have heq : row (n+1) (fun i => a i - diag A f i) z = row (n+1) a z - P (z • f) := by
    rw [hp,ray_eval]
    simp only [row,smul_sub,Finset.sum_sub_distrib]
  rw [heq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P g) _).trans (by linarith)

end KAM.I.Jet
