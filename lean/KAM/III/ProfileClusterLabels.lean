import KAM.III.ProfileForwardGolden
import KAM.III.PairQuietReturns

/-! Exact nearest-integer labels of the cluster lattice. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip

def clusterTheta {ω : ℝ} (u : CF.Pair ω) : ℝ := u.y/u.x

theorem clusterTheta_bounds {ω : ℝ} (u : CF.Pair ω) :
    0 < clusterTheta u ∧ clusterTheta u < 1 :=
  ⟨div_pos u.hy u.xp,(div_lt_one u.xp).mpr u.hyx⟩

theorem pair_error_scale {ω : ℝ} (u : CF.Pair ω) :
    u.x = 1/((u.Q:ℝ)+clusterTheta u*(u.q:ℝ)) := by
  have h : 0 < (u.Q:ℝ)+clusterTheta u*(u.q:ℝ) :=
    add_pos_of_pos_of_nonneg u.Qpos (mul_nonneg (clusterTheta_bounds u).1.le u.qpos.le)
  apply (eq_div_iff h.ne').mpr
  unfold clusterTheta
  field_simp [u.xp.ne']
  nlinarith only [u.det]

theorem cluster_labels {ω : ℝ} (u : CF.Pair ω) (i n : ℤ) :
    ∃! z : ℤ × ℤ, i=z.1*(u.Q:ℤ)+z.2*(u.q:ℤ) ∧ n=z.1*u.P+z.2*u.p := by
  have hd := History.pair_integer_det u
  let a := u.ε*((u.q:ℤ)*n-u.p*i)
  let l := u.ε*(u.P*i-(u.Q:ℤ)*n)
  have h₁ : i=a*(u.Q:ℤ)+l*(u.q:ℤ) := by
    dsimp only [a,l]
    linear_combination -i*hd
  have h₂ : n=a*u.P+l*u.p := by
    dsimp only [a,l]
    linear_combination -n*hd
  refine ⟨(a,l),⟨h₁,h₂⟩,?_⟩
  rintro ⟨a',l'⟩ ⟨h₁',h₂'⟩
  apply Prod.ext <;> dsimp only [a,l,Prod.fst,Prod.snd] at *
  · linear_combination -a'*hd - u.ε*(u.q:ℤ)*h₂' + u.ε*u.p*h₁'
  · linear_combination -l'*hd - u.ε*u.P*h₁' + u.ε*(u.Q:ℤ)*h₂'

theorem cluster_signed_error {ω : ℝ} (u : CF.Pair ω) {i n a l : ℤ}
    (hi : i=a*(u.Q:ℤ)+l*(u.q:ℤ)) (hn : n=a*u.P+l*u.p) :
    (u.ε:ℝ)*((i:ℝ)*ω-n)=u.x*((l:ℝ)-(a:ℝ)*clusterTheta u) := by
  have he : u.x*clusterTheta u=u.y := by
    unfold clusterTheta
    field_simp [u.xp.ne']
  calc
    _ = (l:ℝ)*((u.ε:ℝ)*((u.q:ℝ)*ω-u.p))-
        (a:ℝ)*((u.ε:ℝ)*(u.P-(u.Q:ℝ)*ω)) := by
      rw [hi,hn]; push_cast; ring
    _ = _ := by rw [u.left,u.right]; linear_combination (a:ℝ)*he

theorem cluster_exact_distance {ω : ℝ} (u : CF.Pair ω) {i a l : ℤ}
    (hi : i=a*(u.Q:ℤ)+l*(u.q:ℤ))
    (hn : round ((i:ℝ)*ω)=a*u.P+l*u.p) :
    err ω i = |(l:ℝ)-(a:ℝ)*clusterTheta u|/((u.Q:ℝ)+clusterTheta u*(u.q:ℝ)) := by
  have H := congrArg abs (cluster_signed_error u hi hn)
  rw [abs_mul,abs_mul,u.esign,one_mul,abs_of_pos u.xp] at H
  change err ω i = _ at H
  rw [H,pair_error_scale u]
  ring

theorem cluster_label_of_small_error {ω : ℝ} (u : CF.Pair ω) {i a l : ℤ}
    (hi : i=a*(u.Q:ℤ)+l*(u.q:ℤ))
    (hsmall : u.x*|(l:ℝ)-(a:ℝ)*clusterTheta u| < 1/2) :
    round ((i:ℝ)*ω)=a*u.P+l*u.p := by
  have H := congrArg abs (cluster_signed_error u hi
    (rfl : a*u.P+l*u.p=a*u.P+l*u.p))
  rw [abs_mul,abs_mul,u.esign,one_mul,abs_of_pos u.xp] at H
  have hh := abs_lt.mp (H.trans_lt hsmall)
  exact round_eq_iff.2 ⟨by linarith only [hh.1],by linarith only [hh.2]⟩

end KAM.III.Profile
