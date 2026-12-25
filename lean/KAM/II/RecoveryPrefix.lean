import KAM.II.RecoveryPath
import KAM.II.RecoveryColumn

/-! Constructing the paths from an increasing family of contractive prefixes.
The mass of a step is the difference of the two prefix norms. -/
namespace KAM.II.Recovery
open Filter

variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem shift_deriv {u : X → Y} {f H : X} {v : Y} {z : ℝ}
    (hd : HasDerivAt (fun y : ℝ => u (f+z • H+y • H)) v 0) :
    HasDerivAt (fun y : ℝ => u (f+y • H)) v z := by
  have hd' := hd.scomp_of_eq z ((hasDerivAt_id' z).sub_const z) (sub_self z).symm
  have hy : ∀ y : ℝ, z+(y-z)=y := by intro y; ring
  simpa only [Function.comp_def,add_assoc,← add_smul,hy,one_smul] using hd'

structure Prefix (P : ℕ → X →L[ℝ] X) (N : ℕ) (H : I → X) (L : I → ℕ) : Prop where
  contract : ∀ j f, ‖P j f‖ ≤ ‖f‖
  nest : ∀ j k, j ≤ k → ∀ f, P j (P k f) = P j f
  embed : ∀ j k, j ≤ k → ∀ f, P k (P j f) = P j f
  unit : ∀ i, ‖H i‖ ≤ 1
  low : ∀ i, P N (H i) = 0
  high : ∀ i, P (L i) (H i) = H i
  freq : ∀ i, N < L i
  step : ∀ j, N ≤ j → ∀ f, ∃ i, L i = j+1 ∧
    P (j+1) f = P j f + (‖P (j+1) f‖ - ‖P j f‖) • H i

namespace Prefix
variable {P : ℕ → X →L[ℝ] X} {N : ℕ} {H : I → X} {L : I → ℕ}
  {u : X → Y} {v : X → I → Y} {t ρ E : ℝ} {ok : X → Prop}

theorem mono (s : Prefix P N H L) {j k : ℕ} (hj : j ≤ k) (f : X) :
    ‖P j f‖ ≤ ‖P k f‖ := by
  simpa only [s.nest j k hj] using s.contract j (P k f)

theorem path (s : Prefix P N H L)
    (der : ∀ i x, ‖x‖ ≤ t → P (L i) x = x →
      HasDerivAt (fun y : ℝ => u (x + y • H i)) (v x i) 0)
    (cmp : ∀ i x, ‖x‖ ≤ t → P (L i) x = x → ok (P N x) →
      ‖v x i‖ ≤ max ρ ‖v (P N x) i‖ + E)
    (f : X) (hf : feasible (P N) ok t f)
    (lim : Tendsto (fun j => u (P j f)) atTop (nhds (u f))) :
    Nonempty (TailPath u H v (P N f) f t ρ E) := by
  let x := fun n => P (N+n) f
  let a := fun n => ‖x (n+1)‖ - ‖x n‖
  have hstep : ∀ n : ℕ, ∃ i, L i = N+n+1 ∧ x (n+1) = x n + a n • H i := by
    intro n
    simpa only [x,a,Nat.add_assoc] using s.step (N+n) (by omega) f
  choose i hi hrec using hstep
  have hnorm : ∀ n, ‖x n‖ ≤ t := fun n => (s.contract _ f).trans hf.1
  have inside : ∀ n z, z ∈ Set.Icc (0:ℝ) (a n) →
      ‖x n + z • H (i n)‖ ≤ t ∧
      P (L (i n)) (x n + z • H (i n)) = x n + z • H (i n) ∧
      P N (x n + z • H (i n)) = P N f := by
    intro n z hz
    refine ⟨(norm_add_le _ _).trans ?_,?_,?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hz.1]
      have hx := (mul_le_of_le_one_right hz.1 (s.unit (i n))).trans hz.2
      unfold a at hx
      linarith [hnorm (n+1)]
    · rw [map_add,map_smul,s.high]
      unfold x
      rw [s.embed (N+n) (L (i n)) (by rw [hi]; omega)]
    · rw [map_add,map_smul,s.low,smul_zero,add_zero]
      exact s.nest _ _ (by omega) _
  refine ⟨⟨x,i,a,rfl,hrec,fun n => sub_nonneg.mpr (s.mono (by omega) f),?_,?_,?_,?_⟩⟩
  · intro n
    unfold a
    rw [Finset.sum_range_sub (fun j => ‖x j‖)]
    exact sub_le_sub (hnorm n) (le_refl _)
  · exact lim.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_add_left n N) tendsto_id)
  · intro n z hz
    obtain ⟨hx,hl,_⟩ := inside n z hz
    have hd := der (i n) _ hx hl
    exact (shift_deriv hd).hasDerivWithinAt
  · intro n z hz
    obtain ⟨hx,hl,hp⟩ := inside n z hz
    have he := cmp (i n) _ hx hl (by rw [hp]; exact hf.2)
    rw [hp] at he
    exact he

end Prefix
end KAM.II.Recovery
