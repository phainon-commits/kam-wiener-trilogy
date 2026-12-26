import KAM.II.ColumnMass

/-! Summation over all integer rows, with an explicit factor for the
two equal reflected contributions. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {ρ J σ M : ℝ} {u v b g : Strip.Seq}


theorem two_sided_sum {a b e d : ℤ → ℝ} {p : ℝ}
    (ha : Summable a) (hb : Summable b) (he : Summable e) (hd : Summable d)
    (h : ∀ i, |a i - p/2*(b i+b (-i))| ≤ e i + p*(d i + d (-i))) :
    |(∑' i, a i) - p * (∑' i, b i)| ≤ (∑' i, e i) + 2*p*(∑' i, d i) := by
  have hb' : Summable (fun i => b (-i)) := (Equiv.neg ℤ).summable_iff.mpr hb
  have hd' : Summable (fun i => d (-i)) := (Equiv.neg ℤ).summable_iff.mpr hd
  have ht := ha.sub ((hb.add hb').mul_left (p/2))
  have hn := he.add ((hd.add hd').mul_left p)
  have hm := (norm_tsum_le_tsum_norm ht.norm).trans
    (ht.norm.tsum_le_tsum (fun i => by rw [Real.norm_eq_abs]; exact h i) hn)
  simp only [Real.norm_eq_abs] at hm
  have h₀ : ∀ f : ℤ → ℝ, (∑' i, f (-i)) = ∑' i, f i := fun f => (Equiv.neg ℤ).tsum_eq f
  rw [ha.tsum_sub ((hb.add hb').mul_left (p/2)),he.tsum_add ((hd.add hd').mul_left p),
    tsum_mul_left,tsum_mul_left,hb.tsum_add hb',hd.tsum_add hd',h₀,h₀] at hm
  convert hm using 1 <;> first | rfl | (apply congrArg abs; ring) | ring


theorem diagonal_split {N : ℕ} (a : Assumptions ω τ γ r s) (hL : 0 < L)
    {z : ℂ} (hz : ‖z‖ = 1) (hr : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u))
    (hreal : RealSeq u) (v : X)
    (he : Wiener.Mem (Wiener.weight s)
      (Jet.unpack s v - flat ω (compose (Jet.unpack r (cosine L z hz)) u)))
    (hd' : Wiener.Mem (Wiener.weight s) (flat ω (conv (D u) (carrier (L:ℤ) u)))) :
    |‖v‖ - rho ω (r-s) N * centralValue ω r s N L (carrier (L:ℤ) u)| ≤
      Wiener.size (Wiener.weight s) (Jet.unpack s v -
        flat ω (compose (Jet.unpack r (cosine L z hz)) u)) +
      2*(L:ℝ)^(-r)*Wiener.size (Wiener.weight s) (flat ω (conv (D u) (carrier (L:ℤ) u))) := by
  let F := carrier (L:ℤ) u
  let g := flat ω (compose (Jet.unpack r (cosine L z hz)) u)
  let V := flat ω (conv (D u) F)
  have ha : Summable (rowMass s (Jet.unpack s v)) := Wiener.mem_coeff (Wiener.weight_pos s) v.val
  have h₀ : Summable (rowMass s (Jet.unpack s v - g)) := he
  have h₁ : Summable (rowMass s V) := hd'
  rw [Jet.unpack_norm s,← sum_portion a hL]
  apply two_sided_sum ha (summable_portion ω s L F) h₀ h₁
  intro i
  refine (abs_sub_le _ (rowMass s g i) _).trans (add_le_add ?_
    (split_error ω r s hL hz hr hu hd hreal i))
  unfold rowMass
  rw [← mul_sub,abs_mul,abs_of_pos (Wiener.weight_pos s i)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (Wiener.weight_pos _ _).le

end KAM.II
