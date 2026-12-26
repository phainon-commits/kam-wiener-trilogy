import KAM.III.FlowUniform
import KAM.III.MomentLoss
import KAM.III.LatticeInverse

/-! Nested physical input layers on a single slow chart. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}


theorem Stage.earlier (s : Stage h C t j K L) (hn : K ≤ n) (hL : n ≤ L) :
    Stage h C t j K n := by
  refine ⟨s.reg,s.ht,s.small,s.one,s.spare,s.split,hn,(Nat.cast_le.mpr hL).trans s.hi,?_,s.valid⟩
  exact fun i hi => (s.guard i hi).trans (weight_mono (radius_anti (s.Kpos.trans_le hn) hL) _)

theorem Link.widen (x : Link ω t K n f ξ) (hn : 0 < n) (hL : n ≤ L) : Link ω t K L f ξ := by
  have he : proj L f = f := by nth_rw 1 [← x.finite]; rw [proj_embed hL,x.finite]
  have hm := x.mem.restrict (Relative.width_anti hn hL)
  exact ⟨x.low,he,hm.1,hm.2.trans x.small,x.real,x.chart⟩

theorem Stage.unique (s : Stage h C t j K L) (x : Link ω t K L f ξ) (y : Link ω t K L f ζ) :
    ξ = ζ := by
  have hh := s.charts x y rfl (le_refl (1:ℝ)) (by rw [sub_self]; intro i; simp)
  simp only [unitStep,sub_self,norm_zero,mul_zero] at hh
  exact sub_eq_zero.mp ((x.mem.sub y.mem).1.size_eq_zero hh)

def bill (f : X) (n : ℕ) := ‖proj (n+1) f-proj n f‖

theorem bill_nn (f : X) (n : ℕ) : 0 ≤ bill f n := norm_nonneg _
theorem bill_eq (f : X) (n : ℕ) : bill f n = ‖proj (n+1) f‖-‖proj n f‖ := by
  have hh := Wiener.proj_sum n (proj (n+1) f)
  rw [proj_nested (Nat.le_succ _)] at hh
  unfold bill
  linarith

theorem prefix_away (f : X) (n : ℕ) : Away ((n+1:ℕ):ℝ) (proj (n+1) f-proj n f) :=
  away_sub (K := n) (by rw [proj_nested (Nat.le_succ _),Wiener.proj_idem]) (by simp)

theorem Stage.telescope (s : Stage h C t j K L) (x : Link ω t K L f ξ)
    {F : Strip.Seq → Strip.Seq} {R : Strip.Seq → ℝ → Prop} {a : ℝ}
    (ha : 0 ≤ a) (hz : R (F 0) 0)
    (hm : ∀ u b c, R u b → b ≤ c → R u c)
    (hadd : ∀ u v b c, R (u-v) b → R v c → R u (b+c))
    (hs : ∀ n : ℕ, K ≤ n → n+1 ≤ L →
      ∀ η δ, Link ω t K (n+1) (proj (n+1) f) η → Link ω t K (n+1) (proj n f) δ →
        R (F η-F δ) (a*bill f n)) :
    R (F ξ) (a*t) := by
  have ht (n : ℕ) (hk : K ≤ n) (hn : n ≤ L)
      (η : Strip.Seq) (he : Link ω t K n (proj n f) η) :
      R (F η) (a*(‖proj n f‖-‖proj K f‖)) := by
    induction n, hk using Nat.le_induction generalizing η with
    | base =>
      rw [(s.earlier le_rfl hn).unique he ((s.earlier le_rfl hn).start x.low),sub_self,mul_zero]
      exact hz
    | succ n hk ih =>
      have hl := (Nat.le_succ _).trans hn
      obtain ⟨δ,hd⟩ := (s.earlier hk hl).new ((Wiener.proj_norm n f).trans x.low)
        (Wiener.proj_idem n f)
      have hu := hadd _ _ _ _ (hs n hk hn η δ he
        (hd.widen (s.Kpos.trans_le hk) (Nat.le_succ _))) (ih hl δ hd)
      refine hm _ _ _ hu (le_of_eq ?_)
      rw [bill_eq]
      ring
  have hx : Link ω t K L (proj L f) ξ := by rw [x.finite]; exact x
  exact hm _ _ _ (ht L s.lo le_rfl ξ hx) (mul_le_mul_of_nonneg_left
    (((sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)).trans x.low) ha)

theorem bound_step {W : ℤ → ℝ} (hw : ∀ k, 0 < W k)
    (u v : Strip.Seq) (b c : ℝ) (hu : Bound W (u-v) b) (hv : Bound W v c) :
    Bound W u (b+c) := by
  have hh := hu.add hv hw
  rwa [sub_add_cancel] at hh

end KAM.III.Flow
