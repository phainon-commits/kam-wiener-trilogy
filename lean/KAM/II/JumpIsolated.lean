import KAM.II.JumpEstimates

noncomputable section
namespace KAM.II.Jump
open I I.Strip

theorem dioph_of_successors {ω β : ℝ} (hw : Irrational ω) (hβ : 0 ≤ β)
    (hd : ∀ n, ((CF.den hw (n+1):ℕ):ℝ) ≤ 2*((CF.den hw n:ℕ):ℝ)^β) :
    dioph ω β 1 := by
  intro i hi
  let k := i.natAbs
  have hk : 1 ≤ k := Int.natAbs_pos.mpr hi
  obtain ⟨n,hn,hQ⟩ := CF.bracket hw hk
  let p := CF.pair hw n
  have hpq : p.q ≤ k := hn
  have hqp : k < p.Q := hQ
  have hpQ : p.q < p.Q := hpq.trans_lt hqp
  have hpow : (p.q:ℝ)^β ≤ (k:ℝ)^β :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hpq) hβ
  have hQ' : (p.Q:ℝ) ≤ 2*(k:ℝ)^β := (hd n).trans
    (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hcord := p.chord_best hpQ hk hqp
  have hs := (p.chord_pair hpQ).1
  have hh := hs.trans (mul_le_mul_of_nonneg_left hcord p.Qpos.le)
  have hnon : 0 ≤ chord ω (k:ℤ) := norm_nonneg _
  have he := mul_le_mul_of_nonneg_right hQ' hnon
  have ht : 1 ≤ chord ω (k:ℤ)*(k:ℝ)^β := by nlinarith
  rw [show |(i:ℝ)| = (k:ℝ) by unfold k; rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]]
  rw [show ‖symbol ω i‖ = chord ω (k:ℤ) from (chord_abs ω i).symm]
  exact ht

/-- Every growth exponent above one can be realized in isolated regular-CF
jumps. The weighted tail beyond each selected successor stays on the
ordinary scale of that successor. -/
theorem isolated_jumps (β A : ℝ) (hβ : 1 < β) (hA : 2*β < A) :
    ∃ ω : ℝ, ∃ hw : Irrational ω, 0 < ω ∧ ω < 1 ∧ dioph ω β 1 ∧
      (∀ n, ((CF.den hw (n+1):ℕ):ℝ) ≤ 2*((CF.den hw n:ℕ):ℝ)^β) ∧
      ∀ N : ℕ, ∃ n ≥ N,
        ((CF.den hw n:ℕ):ℝ)^β/2 ≤ (CF.den hw (n+1):ℝ) ∧
        (∀ j : ℕ, n+1 ≤ j →
          ((CF.den hw j:ℕ):ℝ)^(-A)*((CF.den hw (j+1):ℕ):ℝ)^2 ≤
            4*((CF.den hw (n+1):ℕ):ℝ)^(2-A)) := by
  obtain ⟨ω,hw,ho,hI,hT⟩ := schedule_realized β A
  have hD (n : ℕ) : ((CF.den hw (n+1):ℕ):ℝ) ≤ 2*((CF.den hw n:ℕ):ℝ)^β := by
    cases n with
    | zero => rw [CF.den_zero, (hT 0).2]; norm_num [trajectory]
    | succ n =>
      rw [(hT (n+1)).2,(hT n).2]
      exact successor_all β A hβ n
  refine ⟨ω,hw,ho,hI,dioph_of_successors hw (by linarith) hD,hD,?_⟩
  intro N
  obtain ⟨n,hn,hJn⟩ := jumps_unbounded β A hA N
  refine ⟨n+1,by omega,?_ ,?_⟩
  · rw [(hT n).2,(hT (n+1)).2]
    exact (successor_on_jump β A hβ n hJn).1
  · intro j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [(hT j).2,(hT (j+1)).2,(hT (n+1)).2]
      exact tail_after_jump β A hβ hA n hJn (by omega)

end KAM.II.Jump

