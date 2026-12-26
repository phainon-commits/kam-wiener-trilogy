import KAM.III.PairQuietOffField
import KAM.III.PairQuietMultiplier

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.III.Slow

theorem mode_lattice (n : ℤ) (U : ℕ) : mode (n*(U:ℤ)) = (U:ℂ)*mode n := by
  unfold mode
  push_cast
  ring

theorem equation_coefficient (b : Bool) (ω : ℝ) (f : Seq) (i : ℤ) :
    inverseEquation b ω f i =
      (if b then 1-wave i (-ω:ℝ) else symbol ω i)*f i := by
  cases b
  · exact Lattice.edge_mul ..
  · simp only [inverseEquation,if_true,Pi.sub_apply,translate,sub_mul,one_mul]

theorem multiplier_coeff_norm {ω : ℝ} (u : CF.Pair ω) (b : Bool) {n : ℤ}
    (hn : n ≠ 0) (hB : |(n:ℝ)| ≤ (u.Q:ℝ)/2)
    (hs : 2*Real.pi*|(n:ℝ)*((u.q:ℝ)*ω-u.p)| ≤ 1) :
    ‖mode n/(if b then 1-wave (n*(u.q:ℤ)) (-ω:ℝ) else symbol ω (n*(u.q:ℤ))) -
        (((u.q:ℝ)*ω-u.p:ℝ):ℂ)⁻¹‖ ≤ Real.pi^2*|(n:ℝ)| := by
  cases b
  · exact lattice_forward_multiplier u hn hB hs
  · exact lattice_backward_multiplier u hn hB hs

theorem lattice_one_more {ω : ℝ} (hw : Irrational ω) (u : CF.Pair ω) (b : Bool)
    {v f : Seq} (he : inverseEquation b ω v=f) (S : Finset ℤ)
    (hN : ∀ n ∈ S, n ≠ 0) (hB : ∀ n ∈ S, |(n:ℝ)| ≤ (u.Q:ℝ)/2)
    (hs : ∀ n ∈ S, 2*Real.pi*|(n:ℝ)*((u.q:ℝ)*ω-u.p)| ≤ 1) (x : ℝ) :
    ‖((u.q:ℂ)⁻¹*(∑ n ∈ S, wave (n*(u.q:ℤ)) x * (D v) (n*(u.q:ℤ)))) -
      (((u.q:ℝ)*ω-u.p:ℝ):ℂ)⁻¹*(∑ n ∈ S, wave (n*(u.q:ℤ)) x*f (n*(u.q:ℤ)))‖^2 ≤
      (∑ n ∈ S, (Real.pi^2*|(n:ℝ)|)^2)*(∑ n ∈ S, ‖f (n*(u.q:ℤ))‖^2) := by
  let m := fun n : ℤ => mode n/(if b then 1-wave (n*(u.q:ℤ)) (-ω:ℝ) else symbol ω (n*(u.q:ℤ)))
  have hEqu (n : ℤ) (hn : n ∈ S) :
      (u.q:ℂ)⁻¹ * (wave (n*(u.q:ℤ)) x * (D v) (n*(u.q:ℤ))) =
        wave (n*(u.q:ℤ)) x * m n * f (n*(u.q:ℤ)) := by
    have hq : (0:ℤ) ≠ u.q := by exact_mod_cast u.qpos.ne
    have hqc : (u.q:ℂ) ≠ 0 := by exact_mod_cast u.qpos.ne'
    have h₀ : n*(u.q:ℤ) ≠ 0 := mul_ne_zero (hN n hn) hq.symm
    have hm : (if b then 1-wave (n*(u.q:ℤ)) (-ω:ℝ) else symbol ω (n*(u.q:ℤ))) ≠ 0 := by
      cases b
      · exact norm_pos_iff.mp (chord_pos hw h₀)
      · have h := (chord_pos hw h₀ : 0 < chord ω _)
        apply norm_pos_iff.mp
        change 0 < ‖(1:ℂ)-wave (n*(u.q:ℤ)) (-ω:ℝ)‖
        rw [norm_sub_rev,← symbol,symbol_flip]
        exact h
    unfold m D
    rw [Coeff.diagonal_apply,mode_lattice,← he,equation_coefficient]
    field_simp [hm,hqc]
  rw [Finset.mul_sum,Finset.sum_congr rfl hEqu]
  exact multiplier_sum S (fun n hn => multiplier_coeff_norm u b (hN n hn)
    (hB n hn) (hs n hn)) x

end KAM.III.History
