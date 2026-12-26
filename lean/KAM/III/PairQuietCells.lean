import KAM.III.PairQuietPoisson

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.III.Profile MeasureTheory Set
open scoped ComplexConjugate

theorem periodic_correlate_two_wraps {f g f₀ g₀ : ℝ → ℂ} {X Y d : ℝ}
    (hp : Function.Periodic f 1) (hd : d ∈ Ico (0:ℝ) 1)
    (hf : ∀ x ∈ Ioc (0:ℝ) 1, f x=f₀ (x-Y))
    (hg : ∀ x ∈ Ioc (0:ℝ) 1, g x=g₀ (x-X))
    (hf₀ : ∀ x, x+Y ∉ Ioc (0:ℝ) 1 → f₀ x=0) :
    (∫ x in (0:ℝ)..1, f (x+d)*conj (g x)) =
      ∫ x in -X..1-X,
        (f₀ (x+d-(Y-X))+f₀ (x+d-(Y-X)-1))*conj (g₀ x) := by
  calc
    _ = ∫ x in (0:ℝ)..1, (f₀ (x+d-Y)+f₀ (x+d-Y-1))*conj (g₀ (x-X)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      dsimp only
      rw [hg x hx]
      congr 1
      by_cases hxd : x+d ≤ 1
      · rw [hf (x+d) ⟨by linarith only [hx.1,hd.1],hxd⟩]
        rw [hf₀ (x+d-Y-1) (by intro h; linarith only [h.1,hxd]),add_zero]
      · have hxd' : x+d= (x+d-1)+1 := by ring
        have hd' : x+d-1 ∈ Ioc (0:ℝ) 1 :=
          ⟨by linarith only [hxd],by linarith only [hx.2,hd.2]⟩
        have h' : f (x+d) = f₀ (x+d-1-Y) := calc
          _ = f (x+d-1) := by conv_lhs => rw [hxd']; exact hp _
          _ = _ := hf _ hd'
        rw [h',hf₀ (x+d-Y) (by intro h; exact hxd (by linarith only [h.2])),zero_add]
        congr 1
        ring
    _ = _ := by
      let F := fun u : ℝ => (f₀ (u+d-(Y-X))+f₀ (u+d-(Y-X)-1))*conj (g₀ u)
      have he (x : ℝ) :
          (f₀ (x+d-Y)+f₀ (x+d-Y-1))*conj (g₀ (x-X)) =
          F (x+(-X)) := by
        unfold F
        have e₁ : x+(-X)+d-(Y-X)=x+d-Y := by ring
        rw [e₁,show x+(-X)=x-X by ring]
      conv_lhs => arg 1; ext x; rw [he]
      change (∫ x in (0:ℝ)..1, F (x+(-X))) = ∫ x in -X..1-X, F x
      rw [intervalIntegral.integral_comp_add_right,zero_add,← sub_eq_add_neg]

theorem cell_grid_correlation {P : ℕ} (hP : 0 < P)
    {f g f₀ g₀ : ℝ → ℂ} {X Y B : ℝ}
    (hm : Measurable f) (hp : Function.Periodic f 1) (hB : ∀ x, ‖f x‖ ≤ B)
    (hμ : MemLp g 2 (volume.restrict (Ioc (0:ℝ) 1)))
    (hf : ∀ x ∈ Ioc (0:ℝ) 1, f x=f₀ (x-Y))
    (hg : ∀ x ∈ Ioc (0:ℝ) 1, g x=g₀ (x-X))
    (hf₀ : ∀ x, x+Y ∉ Ioc (0:ℝ) 1 → f₀ x=0) :
    HasSum (fun i : ℤ => if (P:ℤ) ∣ i then unitCoeff f i * conj (unitCoeff g i) else 0)
      ((P:ℂ)⁻¹ * ∑ j ∈ Finset.range P, ∫ x in -X..1-X,
        (f₀ (x+(j:ℝ)/P-(Y-X))+f₀ (x+(j:ℝ)/P-(Y-X)-1))*conj (g₀ x)) := by
  have hs := periodic_bounded_grid_correlation hP hm hp hB hμ
  convert hs using 1
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  symm
  refine periodic_correlate_two_wraps hp ⟨by positivity, ?_⟩ hf hg hf₀
  have h : (j:ℝ) < P := Nat.cast_lt.mpr (Finset.mem_range.mp hj)
  exact (div_lt_one (Nat.cast_pos.mpr hP)).2 h

end KAM.III.History
