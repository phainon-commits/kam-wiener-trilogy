import KAM.I.FormalProductBudget

namespace KAM.I.Coeff.Mask

/-- Product weight over precisely the labels present in the monomial. -/
def productWeight : {n : ℕ} → Mask n → (Fin n → ℝ) → ℝ
  | _, .empty, _ => 1
  | n+1, .snoc S b, w =>
    S.productWeight (fun i => w i.castSucc) * (if b then w (Fin.last n) else 1)

theorem productWeight_nonneg {n : ℕ} (S : Mask n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ S.productWeight w := by
  induction S with
  | empty => exact zero_le_one
  | snoc S b ih =>
    exact mul_nonneg (ih _ (fun i => hw _)) (by cases b <;> simp [hw])

theorem productWeight_split {n : ℕ} (S : Mask n) {T V : Mask n}
    (h : (T,V) ∈ S.splits) (w : Fin n → ℝ) :
    T.productWeight w * V.productWeight w = S.productWeight w := by
  induction S with
  | empty =>
    simp only [splits,List.mem_singleton] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact one_mul _
  | @snoc n S b ih =>
    cases b with
    | false =>
      simp only [splits,List.mem_map] at h
      obtain ⟨⟨A,B⟩,hm,he⟩ := h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simpa [productWeight] using ih hm (fun i => w i.castSucc)
    | true =>
      simp only [splits,List.mem_append,List.mem_map] at h
      rcases h with h | h
      · obtain ⟨⟨A,B⟩,hm,he⟩ := h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        simp only [productWeight, Bool.false_eq_true, if_false, if_true, mul_one, ← mul_assoc]
        rw [ih hm]
      · obtain ⟨⟨A,B⟩,hm,he⟩ := h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        simp only [productWeight, Bool.false_eq_true, if_false, if_true, mul_one]
        rw [mul_right_comm, ih hm]

end KAM.I.Coeff.Mask

namespace KAM.I.Coeff.Laurent

/-- Fourier coefficient budget, with a separate weight for each label. -/
def WeightedRows (w : Fin n → ℝ) (C : ℝ) (f : Modes (Jet ℂ n)) : Prop :=
  ∀ (S : Mask n) (i : ℤ), ‖S.coefficient (f.coeff i)‖ ≤ C*S.productWeight w

theorem WeightedRows.mul {k : Fin n → ℤ} {w : Fin n → ℝ} {A B : ℝ}
    {f g : Modes (Jet ℂ n)} (hf : HasMomentum k f)
    (hw : ∀ i, 0 ≤ w i) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : WeightedRows w A f) (hG : WeightedRows w B g) :
    WeightedRows w ((2 : ℝ)^(2*n)*A*B) (f*g) := by
  intro S j
  have hsplit (T V : Mask n) (h : (T,V) ∈ S.splits) (i : ℤ) :
      ‖T.coefficient (f.coeff i)*V.coefficient (g.coeff (j-i))‖ ≤
        A*B*S.productWeight w := by
    rw [norm_mul]
    calc
      _ ≤ (A*T.productWeight w)*(B*V.productWeight w) :=
        mul_le_mul (hF T i) (hG V (j-i)) (norm_nonneg _)
          (mul_nonneg hA (T.productWeight_nonneg w hw))
      _ = _ := by rw [← S.productWeight_split h]; ring
  have hn : 0 ≤ A*B*S.productWeight w :=
    mul_nonneg (mul_nonneg hA hB) (S.productWeight_nonneg w hw)
  apply (product_row_norm hf g S j _ hn hsplit).trans
  have hp : (2 : ℝ)^(2*S.weight) ≤ (2 : ℝ)^(2*n) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 S.weight_le)
  calc
    _ ≤ (2 : ℝ)^(2*n)*(A*B*S.productWeight w) := mul_le_mul_of_nonneg_right hp hn
    _ = _ := by ring

end KAM.I.Coeff.Laurent

