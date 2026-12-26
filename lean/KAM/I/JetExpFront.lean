import KAM.I.JetFront

/-! In the shifted exponential, the term made solely from order-one
children yields a quantitative lower bound. -/
namespace KAM.I.Jet
open Strip

theorem exp_front {r : ℤ} {Z : ℂ} {x : ℝ} (hx : 0 ≤ x)
    {a : ℝ → Coeffs} {n j : ℕ} (hj : j < n) (d : ℕ)
    (h : ∀ i : ℕ, i < j → Front r (fun t => a t (i+1)) (i+1) (Z^(i+1))
      (if i=0 then x else 0) 0) :
    Front r (fun t => expCoeff (a t) d n j) j (Z^j) (x^j / (d+j).factorial) 0 := by
  induction n generalizing j d with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simp only [Nat.cast_zero,pow_zero,Nat.add_zero,one_div]
      change Front r (fun _ => spike 0 (d.factorial:ℂ)⁻¹) 0 1 (d.factorial:ℝ)⁻¹ 0
      exact ⟨0,Slope.const (FiniteModes.spike_finite _ _),
        by simpa using Top.spike 0 1 (d.factorial:ℝ)⁻¹,Top.zero _ _⟩
    | succ j =>
      let F (i : ℕ) (t : ℝ) := conv (a t (i+1)) (expCoeff (a t) (d+1) n (j-i))
      have hv (i : ℕ) (hi : i < j+1) :
          Front r (F i) ↑(j+1:ℕ) (Z^(j+1))
            ((if i=0 then x else 0)*(x^(j-i)/(d+1+(j-i)).factorial)) 0 := by
        have he := ih (j := j-i) (by omega) (d+1) (fun k hk => h k (by omega))
        have hp := (h i hi).product he (by split <;> positivity) le_rfl (by positivity) le_rfl
        rw [show (i:ℤ)+1+↑(j-i:ℕ) = ↑(j+1:ℕ) by omega,
          ← pow_add,show i+1+(j-i)=j+1 by omega,zero_mul,mul_zero,zero_add] at hp
        exact hp
      change Front r (fun t => ∑ i ∈ Finset.range (j+1), F i t) _ _ _ _
      apply Front.single (F := F) _ 0 (by simp)
      · simpa only [if_true,Nat.sub_zero,show d+1+j=d+(j+1) by omega,
          ← mul_div_assoc,← pow_succ'] using hv 0 (Nat.succ_pos _)
      · intro i hi hn
        simpa [hn] using hv i (Finset.mem_range.mp hi)

end KAM.I.Jet
