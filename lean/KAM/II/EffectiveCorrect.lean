import KAM.II.EffectiveReciprocal
import KAM.II.EffectiveCompose

/-! One polynomial Jacobi correction, tested against the exact normalized solution. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip Newton

def correction (ω : ℝ) (W n : ℕ) (F v : Strip.Seq) :=
  JacobiResponse ω v (geom (jacobi ω v) n) (finiteCompose W n F v - secondDiff ω v)

def meanError (R : ℝ) (n : ℕ) := 3*(1/2:ℝ)^n + 16*R
def sourceError (M ε η : ℝ) := η + M*ε*ε
def stepError (J R M ε η : ℝ) (n : ℕ) :=
  J^2 * (160*R*((4+M)*ε + sourceError M ε η) +
    300*meanError R n*((4+M)*ε + sourceError M ε η) + 120*sourceError M ε η)

variable {ω τ γ ρ σ J R M ε η X : ℝ} {F u v : Strip.Seq} {W n : ℕ}

theorem correction_bound (hω : Irrational ω) (hd : dioph ω τ γ) (ht : 0 ≤ τ)
    (hg : 0 < γ) (hs : 0 < σ) (hr : 2*σ < ρ) (hw : ρ ≤ 1) (hc : SingleCost ω σ J)
    (hF : Force F) (hW : Jet.Supported (Wiener.indices W) F) (h : Smooth X M F)
    (hu : Solution ω ρ F u) (hur : RealSeq u) (hv : Mem ρ v) (hz : v 0 = 0)
    (hm : Mem ρ (D v)) (hv' : size ρ v ≤ 1) (he : size ρ (u-v) ≤ ε)
    (hr' : 2*ρ+ε ≤ X) (hη : size ρ F * expCost W n ≤ η)
    (hR : size ρ (D (v-u)) ≤ R) (hR' : R ≤ 1/16) (hn : meanError R n ≤ 1/8) :
    Mem (ρ-σ-σ) (v + correction ω W n F v - u) ∧
    size (ρ-σ-σ) (v + correction ω W n F v - u) ≤ stepError J R M ε η n := by
  have hp : 0 < ρ := by linarith
  have hh : size ρ (D v) ≤ 1/8 := by
    have ha := ((hm.sub hu.deriv).1.add hu.deriv).2
    rw [sub_add_cancel] at ha
    rw [show D (v-u) = D v - D u by funext i;simp [D,mul_sub]] at hR
    linarith [hu.small]
  have hp₁ := slope_close hm hu.deriv hh (hu.small.trans (by norm_num)) hR
  obtain ⟨b,hb,hb',hjb,hb₀,hbu⟩ := slope_reciprocal_small ω hp.le hu.deriv hu.small
  have hgp := geom_pair hp.le (hp₁.jacobi ω hp.le) (jac_small ω hp.le hm hh) hb hb' hjb n
  have hgm := mean_safe hgp (hbu.trans (by linarith [hu.small])) hn
  have hη₀ := (size_nonneg _ _).trans ((finiteCompose_error hp.le hv hv' hW n).trans hη)
  have hx : SupBound ρ η (finiteCompose W n F v - compose F v) :=
    fun _ hzz => (((finiteCompose_mem hp.le hv _ _ _).sub
      (compose_bound hv hp.le (hF.1 _)).1).1.eval_bound hzz.le).trans
        ((finiteCompose_error hp.le hv hv' hW n).trans hη)
  have hps := source_pair hF hu hur hv he h hr' hp (finiteCompose_mem hp.le hv _ _ _) hx hη₀
  have hgap := response_pair hp₁ hgp hgm hb₀ hps hd ht hg hs hr hw hc
  have heq := lin_left hω hp hF hu (hu.mem.sub hv).1 (by simp [hu.normalized,hz]) hb hjb
    (norm_pos_iff.mp (by linarith))
  rw [heq] at hgap
  rw [show v + correction ω W n F v - u = correction ω W n F v - (u-v) by abel]
  exact ⟨(hgap.left.sub hgap.right).1,hgap.gap⟩

end KAM.II.Effective
