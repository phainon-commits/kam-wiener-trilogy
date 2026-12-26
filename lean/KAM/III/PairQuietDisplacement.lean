import KAM.III.PairQuietFlux

noncomputable section
namespace KAM.III.History.Flux

theorem displacement_lipschitz {F D : ℝ → ℝ} {B : ℝ}
    (hF : ∀ x, HasDerivAt F (D x) x) (hD : ∀ x, |D x| ≤ B) (x y : ℝ) :
    |F y-F x| ≤ B*|y-x| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := D) (fun t _ => (hF t).hasDerivWithinAt)
    (fun t _ => by simpa only [Real.norm_eq_abs] using hD t)
    convex_univ (Set.mem_univ x) (Set.mem_univ y)

theorem edge_iterate {F : ℝ → ℝ} {ω B : ℝ} (hF : ∀ x, |edge ω F x| ≤ B)
    (n : ℕ) (x : ℝ) :
    |F (x+(n:ℝ)*ω)-F x| ≤ (n:ℝ)*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    rw [show x+((n:ℝ)*ω+ω)=x+(n:ℝ)*ω+ω by ring]
    calc
      _ ≤ |edge ω F (x+(n:ℝ)*ω)| + |F (x+(n:ℝ)*ω)-F x| := by
        rw [← sub_add_sub_cancel (F (x+(n:ℝ)*ω+ω)) (F (x+(n:ℝ)*ω)) (F x)]
        exact abs_add_le _ _
      _ ≤ B+(n:ℝ)*B := add_le_add (hF _) ih
      _ = _ := by ring

theorem edge_integer {F : ℝ → ℝ} {ω B : ℝ} (hF : ∀ x, |edge ω F x| ≤ B)
    (n : ℤ) (x : ℝ) :
    |F (x+(n:ℝ)*ω)-F x| ≤ |(n:ℝ)| *B := by
  cases n with
  | ofNat n =>
    change |F (x+(n:ℝ)*ω)-F x| ≤ |(n:ℝ)| * B
    rw [abs_of_nonneg (a := (n:ℝ)) (Nat.cast_nonneg n)]
    exact edge_iterate hF n x
  | negSucc n =>
    have h := edge_iterate hF (n+1) (x-((n+1:ℕ):ℝ)*ω)
    rw [sub_add_cancel,abs_sub_comm] at h
    simpa only [Int.cast_negSucc,Int.cast_natCast,Nat.cast_succ,neg_mul,← sub_eq_add_neg,
      abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1)] using h

theorem nearOrbit_shift {F D : ℝ → ℝ} {ω E B θ : ℝ} {n m : ℤ}
    (hp : Function.Periodic F 1) (hF : ∀ x, HasDerivAt F (D x) x)
    (hD : ∀ x, |D x| ≤ B) (hE : ∀ x, |edge ω F x| ≤ E) (x : ℝ) :
    |F (x+θ)-F x| ≤ |(n:ℝ)| *E+B*|θ-((n:ℝ)*ω+(m:ℝ))| := by
  have hperiod : F (x+((n:ℝ)*ω+(m:ℝ))) = F (x+(n:ℝ)*ω) := by
    rw [← add_assoc]
    simpa using hp.int_mul m (x+(n:ℝ)*ω)
  have hd := displacement_lipschitz hF hD (x+((n:ℝ)*ω+(m:ℝ))) (x+θ)
  rw [hperiod,show x+θ-(x+((n:ℝ)*ω+(m:ℝ)))=θ-((n:ℝ)*ω+(m:ℝ)) by ring] at hd
  calc
    _ ≤ |F (x+θ)-F (x+(n:ℝ)*ω)| + |F (x+(n:ℝ)*ω)-F x| := by
      rw [← sub_add_sub_cancel (F (x+θ)) (F (x+(n:ℝ)*ω)) (F x)]
      exact abs_add_le _ _
    _ ≤ _ := (add_le_add hd (edge_integer hE n x)).trans_eq (add_comm _ _)

theorem prefactor_nearOrbit_shift {F D A B v : ℝ → ℝ} {ω E K C M D₀ θ : ℝ}
    {n m : ℤ} (hp : Function.Periodic F 1)
    (hF : ∀ x, HasDerivAt F (D x) x) (hD : ∀ x, |D x| ≤ K)
    (hE : ∀ x, |edge ω F x| ≤ E) (hA : ∀ x, HasDerivAt A (B x) x)
    (hB : ∀ x, |B x| ≤ C) (hM : ∀ x, |A x| ≤ M) (h₀ : ∀ x, |F x| ≤ D₀)
    (hv : Function.Periodic v θ) (x : ℝ) :
    |A (x+θ+v (x+θ))*F (x+θ)-A (x+v x)*F x| ≤
      M*(|(n:ℝ)| *E + K*|θ-((n:ℝ)*ω+(m:ℝ))|)+C*|θ| *D₀ := by
  have ha := displacement_lipschitz hA hB (x+v x) (x+θ+v (x+θ))
  rw [hv x,show x+θ+v x-(x+v x)=θ by ring] at ha
  rw [show A (x+θ+v (x+θ))*F (x+θ)-A (x+v x)*F x =
    A (x+θ+v (x+θ))*(F (x+θ)-F x) + (A (x+θ+v (x+θ))-A (x+v x))*F x by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (hM _) (nearOrbit_shift (n:=n) (m:=m) hp hF hD hE x)
      (abs_nonneg _) ((abs_nonneg _).trans (hM (x+θ+v (x+θ)))))
    (mul_le_mul (by simpa only [hv x] using ha) (h₀ x) (abs_nonneg _) ((abs_nonneg _).trans ha))

end KAM.III.History.Flux
