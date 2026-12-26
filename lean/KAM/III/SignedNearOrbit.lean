import KAM.III.SignedDistance
import KAM.I.ConvergentBest

/-! Integer orbit labels before replacing the true rotation by the
physical rational grid at U. -/
noncomputable section
namespace KAM.III
open KAM.I

structure NearOrbit (ω S B : ℝ) (N : ℕ) where
  lag : ℕ → ℤ
  winding : ℕ → ℤ
  lag_bound : ∀ i < N, |(lag i:ℝ)| ≤ B
  size_bound : ∀ i < N, |(lag i:ℝ)*ω-winding i| ≤ 5*(N:ℝ)/S
  separation_lo : ∀ i < N, ∀ j < N, i ≠ j →
    (cellDistance i j:ℝ)/(2*S) ≤ |((lag i:ℝ)*ω-winding i)-((lag j:ℝ)*ω-winding j)|
  separation_hi : ∀ i < N, ∀ j < N,
    |((lag i:ℝ)*ω-winding i)-((lag j:ℝ)*ω-winding j)| ≤
      6*(cellDistance i j:ℝ)/S

theorem real_cellDistance (i j : ℕ) : |(i:ℝ)-j| = cellDistance i j := by
  rcases le_total i j with h|h
  · rw [cellDistance_sub_right h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [cellDistance_sub_left h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem cellDistance_ge_one {i j : ℕ} (h : i ≠ j) : 1 ≤ cellDistance i j := by
  unfold cellDistance
  omega

theorem convergent_det_int {ω : ℝ} (u : CF.Pair ω) :
    u.ε*((u.q:ℤ)*u.P-(u.Q:ℤ)*u.p) = 1 := by
  have h := u.det
  rw [← u.left,← u.right] at h
  have hr : (u.ε:ℝ)*((u.q:ℝ)*u.P-(u.Q:ℝ)*u.p)=1 := by linarith only [h]
  exact_mod_cast hr

theorem convergent_successor_error {ω : ℝ} (u : CF.Pair ω) :
    |ω-(u.P:ℝ)/(u.Q:ℝ)| ≤ ((u.Q:ℝ)^2)⁻¹ := by
  have he := congrArg abs u.right
  rw [abs_mul,u.esign,one_mul,abs_of_pos u.hy] at he
  rw [show ω-(u.P:ℝ)/(u.Q:ℝ) = -((u.P:ℝ)-u.Q*ω)/(u.Q:ℝ) by field_simp [u.Qpos.ne']; ring,
    abs_div,abs_neg,he,abs_of_pos u.Qpos,← inv_pow]
  have h : u.y ≤ (u.Q:ℝ)⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ u.Qpos).2 (by linarith [u.y_upper])
  have hr := div_le_div_of_nonneg_right h u.Qpos.le
  simpa only [div_eq_mul_inv,pow_two] using hr

def nearOrbit_bounded {ω S : ℝ} (u : CF.Pair ω) (hS : 0 < S)
    (hSQ : S ≤ u.Q) (hQS : (u.Q:ℝ) ≤ 2*S) (N : ℕ) :
    NearOrbit ω S (2*S) N := by
  let raw := fun i : ℕ => (4:ℤ)*i*u.ε*u.q
  let L := fun i => raw i % (u.Q:ℤ)
  let M := fun i => (4:ℤ)*i*u.ε*u.p-(raw i / (u.Q:ℤ))*u.P
  have hQz : (0:ℤ) < (u.Q:ℤ) := by exact_mod_cast u.hq.trans u.hQ
  have hL₀ (i : ℕ) : 0 ≤ L i := Int.emod_nonneg _ hQz.ne'
  have hL₁ (i : ℕ) : L i < (u.Q:ℤ) := Int.emod_lt_of_pos _ hQz
  have hdet := convergent_det_int u
  have hEq (i : ℕ) : L i*u.P-(4:ℤ)*i = M i*(u.Q:ℤ) := by
    have hraw : L i + (u.Q:ℤ)*(raw i/(u.Q:ℤ)) = raw i := Int.emod_add_mul_ediv _ _
    have hdet' : (u.ε*u.q)*u.P = 1+u.ε*u.Q*u.p := by linarith only [hdet]
    unfold M
    linear_combination (u.P:ℤ)*hraw + (4:ℤ)*i*hdet'
  have hL₀' (i : ℕ) : 0 ≤ (L i:ℝ) := by exact_mod_cast hL₀ i
  have hL₁' (i : ℕ) : (L i:ℝ) ≤ u.Q := by exact_mod_cast (hL₁ i).le
  let angle := fun i : ℕ => (L i:ℝ)*ω-M i
  let base := fun i : ℕ => (4:ℝ)*i/u.Q
  have hangle (i : ℕ) : angle i-base i = (L i:ℝ)*(ω-(u.P:ℝ)/(u.Q:ℝ)) := by
    have hi : (L i:ℝ)*u.P-4*(i:ℝ) = (M i:ℝ)*(u.Q:ℝ) := by exact_mod_cast hEq i
    dsimp [angle,base]
    field_simp [u.Qpos.ne']
    linear_combination hi
  have herr (i : ℕ) : |angle i-base i| ≤ (u.Q:ℝ)⁻¹ := by
    rw [hangle,abs_mul,abs_of_nonneg (hL₀' i)]
    refine (mul_le_mul (hL₁' i) (convergent_successor_error u) (abs_nonneg _) u.Qpos.le).trans_eq ?_
    field_simp [u.Qpos.ne']
  have hdiff (i j : ℕ) : |base i-base j| = 4*(cellDistance i j:ℝ)/u.Q := by
    have he : base i-base j = (4:ℝ)/(u.Q:ℝ)*((i:ℝ)-j) := by dsimp [base]; ring
    rw [he,abs_mul,abs_of_pos (div_pos (by norm_num : (0:ℝ) < 4) u.Qpos),real_cellDistance]
    ring
  have hgap (i j : ℕ) : |(angle i-angle j)-(base i-base j)| ≤ 2*(u.Q:ℝ)⁻¹ := by
    rw [show (angle i-angle j)-(base i-base j)=(angle i-base i)-(angle j-base j) by ring]
    exact (abs_sub _ _).trans ((add_le_add (herr i) (herr j)).trans_eq (by ring))
  refine ⟨L,M,?_,?_,?_,?_⟩
  · intro i _
    rw [abs_of_nonneg (hL₀' i)]
    exact (hL₁' i).trans hQS
  · intro i hi
    have hbase : 0 ≤ base i := by dsimp [base]; positivity
    have haux : |angle i| ≤ |angle i-base i|+|base i| := by
      simpa only [sub_add_cancel] using abs_add_le (angle i-base i) (base i)
    rw [abs_of_nonneg hbase] at haux
    refine (haux.trans (add_le_add (herr i) le_rfl)).trans ?_
    have hi' : (i:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hi
    dsimp [base]
    rw [inv_eq_one_div,← add_div]
    exact (div_le_div_of_nonneg_right (by linarith : (1:ℝ)+4*i ≤ 5*(N:ℝ)) u.Qpos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hS hSQ)
  · intro i _ j _ hij
    have hdist : (1:ℝ) ≤ cellDistance i j := by exact_mod_cast cellDistance_ge_one hij
    have htri : |base i-base j| ≤ |(angle i-angle j)-(base i-base j)|+|angle i-angle j| := by
      have hh := abs_sub_le (base i-base j) (angle i-angle j) 0
      simpa only [sub_zero,abs_sub_comm (base i-base j) (angle i-angle j)] using hh
    rw [hdiff] at htri
    have he : (cellDistance i j:ℝ)/S ≤ 2*(cellDistance i j:ℝ)/u.Q := by
      apply (div_le_div_iff₀ hS u.Qpos).2
      exact mul_le_mul_of_nonneg_left hQS (by positivity) |>.trans_eq (by ring)
    have he' : 2*(cellDistance i j:ℝ)/u.Q ≤ |angle i-angle j| := by
      rw [div_eq_inv_mul] at htri ⊢
      have hq := mul_le_mul_of_nonneg_left hdist (show 0 ≤ (2:ℝ)*(u.Q:ℝ)⁻¹ by positivity)
      linarith [hgap i j]
    exact (div_le_div_of_nonneg_left (by positivity) hS (by linarith : S ≤ 2*S)).trans (he.trans he')
  · intro i _ j _
    by_cases hij : i=j
    · subst j
      simp [cellDistance]
    have hdist : (1:ℝ) ≤ cellDistance i j := by exact_mod_cast cellDistance_ge_one hij
    have htri : |angle i-angle j| ≤ |(angle i-angle j)-(base i-base j)|+|base i-base j| := by
      simpa only [sub_add_cancel] using abs_add_le ((angle i-angle j)-(base i-base j)) (base i-base j)
    rw [hdiff] at htri
    refine (htri.trans (add_le_add (hgap i j) le_rfl)).trans ?_
    have hh := mul_le_mul_of_nonneg_left hdist (show 0 ≤ (2:ℝ)*(u.Q:ℝ)⁻¹ by positivity)
    have hq : 2*(u.Q:ℝ)⁻¹+4*(cellDistance i j:ℝ)/u.Q ≤ 6*(cellDistance i j:ℝ)/u.Q := by
      simp only [div_eq_inv_mul]
      linarith
    exact hq.trans (div_le_div_of_nonneg_left (by positivity) hS hSQ)


def nearOrbit_largeJump {ω S : ℝ} (u : CF.Pair ω) (hS : 0 < S)
    (hSQ : S ≤ u.Q) (N : ℕ) :
    NearOrbit ω S (2*(N:ℝ)/S*(u.q:ℝ)*u.Q) N := by
  let t := ⌈((u.Q:ℝ)/S)⌉₊
  let ℓ := fun i : ℕ => (i:ℤ)*t*u.q
  let k := fun i : ℕ => (i:ℤ)*t*u.p
  let e := (u.q:ℝ)*ω-u.p
  have ht₀ : (u.Q:ℝ)/S ≤ t := Nat.le_ceil _
  have ht₁ : (t:ℝ) ≤ 2*(u.Q:ℝ)/S := by
    have ht := (Nat.ceil_lt_add_one (show 0 ≤ (u.Q:ℝ)/S by positivity)).le
    have hq : 1 ≤ (u.Q:ℝ)/S := (one_le_div hS).2 hSQ
    change (t:ℝ) ≤ (u.Q:ℝ)/S + 1 at ht
    calc
      _ ≤ _ := ht
      _ ≤ _ := by rw [mul_div_assoc]; linarith
  have he : |e| = u.x := by
    have h := congrArg abs u.left
    rwa [abs_mul,u.esign,one_mul,abs_of_pos u.xp] at h
  have he₁ : 1/(2*(u.Q:ℝ)) ≤ |e| := by
    rw [he,div_le_iff₀ (mul_pos (by norm_num) u.Qpos)]
    have hq : (u.q:ℝ) ≤ u.Q := Nat.cast_le.mpr u.hQ
    nlinarith [u.x_lower,mul_nonneg u.xp.le (sub_nonneg.mpr hq)]
  have he₂ : |e| ≤ 1/(u.Q:ℝ) := by
    rw [he,le_div_iff₀ u.Qpos]
    linarith [u.x_upper]
  have hstep₀ : 1/(2*S) ≤ (t:ℝ)*|e| := by
    have h := mul_le_mul ht₀ he₁ (by positivity) (Nat.cast_nonneg _)
    refine (le_of_eq ?_).trans h
    field_simp [u.Qpos.ne',hS.ne']
  have hstep₁ : (t:ℝ)*|e| ≤ 2/S := by
    have h := mul_le_mul ht₁ he₂ (abs_nonneg _) (by positivity)
    refine h.trans_eq ?_
    field_simp [u.Qpos.ne',hS.ne']
  have hpoint (i : ℕ) : (ℓ i:ℝ)*ω-k i = (i:ℝ)*(t:ℝ)*e := by
    dsimp [ℓ,k,e]
    push_cast
    ring
  have hdiff (i j : ℕ) : |((ℓ i:ℝ)*ω-k i)-((ℓ j:ℝ)*ω-k j)| =
      (cellDistance i j:ℝ)*((t:ℝ)*|e|) := by
    rw [hpoint,hpoint,show (i:ℝ)*(t:ℝ)*e-(j:ℝ)*(t:ℝ)*e = ((i:ℝ)-j)*((t:ℝ)*e) by ring,
      abs_mul,abs_mul,real_cellDistance,abs_of_nonneg (Nat.cast_nonneg _)]
  refine ⟨ℓ,k,?_,?_,?_,?_⟩
  · intro i hi
    have hi' : (i:ℝ) ≤ N := Nat.cast_le.mpr hi.le
    dsimp [ℓ]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (N:ℝ)*(2*(u.Q:ℝ)/S)*(u.q:ℝ) := by gcongr
      _ = _ := by ring
  · intro i hi
    rw [hpoint,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)]
    have hi' : (i:ℝ) ≤ N := Nat.cast_le.mpr hi.le
    calc
      _ = (i:ℝ)*((t:ℝ)*|e|) := by ring
      _ ≤ (N:ℝ)*(2/S) := mul_le_mul hi' hstep₁ (by positivity) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (by linarith [Nat.cast_nonneg (α := ℝ) N]) hS.le
  · intro i _ j _ _
    have hdist : 0 ≤ (cellDistance i j:ℝ) := Nat.cast_nonneg _
    rw [hdiff,div_eq_inv_mul]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hstep₀ hdist)
  · intro i _ j _
    rw [hdiff]
    exact (mul_le_mul_of_nonneg_left hstep₁ (Nat.cast_nonneg _)).trans (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by linarith [Nat.cast_nonneg (α := ℝ) (cellDistance i j)]) hS.le)

end KAM.III
