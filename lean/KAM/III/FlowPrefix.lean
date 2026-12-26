import KAM.III.FlowChange
import KAM.III.FlowBands
import KAM.III.HighPrefix

/-! The full first inverse on the same strip, up to frequencies strictly below P. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ρ R M N ω B : ℝ} {F u v w ξ ζ : Strip.Seq} {z : ℂ}
variable {hw : Irrational ω} {P : ℕ}

def invCost := 2 * Real.sqrt spacingConstant

theorem invCost_pos : 0 < invCost := by
  unfold invCost; have := spacingConstant_pos; positivity

theorem prefix_inverse (h : SparsePairs hw) (j : ℕ)
    (hp : 0 < ρ) (he : u-translate (-ω) u = v) (hv : Mem ρ v)
    (hb : ∀ z ∈ tube ρ, ‖eval v z‖ ≤ B) :
    size ρ ((early (h.P j)).indicator u) ≤ invCost * (h.P j:ℝ) * B := by
  let P := h.P j
  have hP : 0 < P := SparsePairs.den_pos hw _
  have hp₁ : 0 < (P:ℝ) := by exact_mod_cast hP
  have hd := prefix_sum (B := P-1) hw (pow_pos hp₁ 2) (fun i hi hi' =>
    High.before_den (k := h.index j+1) hw hi (show i < P by omega))
  have hC := Real.sqrt_pos_of_pos spacingConstant_pos
  have hs (t : Finset ℤ) (ht : ∀ k ∈ t, k ∈ early P) :
      ∑ i ∈ t, ((chord ω i)⁻¹)^2 ≤ (Real.sqrt spacingConstant * (P:ℝ))^2 := by
    rw [mul_pow,Real.sq_sqrt spacingConstant_pos.le]
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)).trans hd
    exact fun k hk => (Wiener.mem_indices _ _).mpr (Nat.le_sub_one_of_lt (ht k hk).2)
  have hh := energy_open hp (fun _ _ hr => (hv.restrict hr.le).1) (fun z hz => hb z hz.le)
  have hu (k) (hk : k ∈ early P) :
      mass (ρ-0) ((early P).indicator u) k ≤ (chord ω k)⁻¹ * mass ρ v k := by
    rw [sub_zero,← backward_mass hk.1 hw he,mass,Set.indicator_of_mem hk]
    exact le_rfl
  have hz (k) (hk : k ∉ early P) : (early P).indicator u k = 0 :=
    Set.indicator_of_notMem hk _
  have ha := hh.of_bound (mul_pos hC hp₁).le (fun i => (chord ω i)⁻¹) hs hu hz
  simpa only [sub_zero,invCost,← mul_assoc,P] using ha.2

def Guard (P : ℕ) (ρ : ℝ) : Prop :=
  ∀ k ∈ late P, (P:ℝ) ≤ weight ρ k

theorem size_rev (ρ : ℝ) (f g : Strip.Seq) : size ρ (f-g) = size ρ (g-f) := by
  rw [← size_neg ρ,neg_sub]

theorem first_bound (h : SparsePairs hw) (j : ℕ)
    (hp : 0 < ρ) (hg : Guard (h.P j) ρ)
    (hz : ξ 0 = 0) (hx : Mem (ρ+ρ) ξ) (hu : Mem ρ u)
    (he : u-translate (-ω) u = v) (hv : Mem ρ v)
    (hb : ∀ z ∈ tube ρ, ‖eval v z‖ ≤ B) :
    size ρ ξ ≤ invCost * (h.P j:ℝ) * B + size ρ (u-ξ) + (h.P j:ℝ)⁻¹ * size (ρ+ρ) ξ := by
  have ht := restrict_tail hx (Nat.cast_pos.mpr (SparsePairs.den_pos hw _) :
    0 < (h.P j:ℝ)) hg
  have hm := (hx.restrict (show ρ ≤ ρ+ρ by linarith)).1
  have hj := join_bound hz hu (hm.sub hu).1 ht.1
  rw [size_rev ρ ξ u] at hj
  exact hj.trans (add_le_add (add_le_add_left (prefix_inverse h j hp he hv hb) _) ht.2)

theorem Path.edge_bound {H J : ℂ → ℂ} {G W : ℝ}
    (h : SparsePairs hw) (j : ℕ) (hp : 0 < ρ) (hg : Guard (h.P j) ρ)
    (p : Path ω F u ξ v ρ R H) (q : Path ω F u ζ w ρ R J) (a : Anchor ω F u R M N)
    (hx : size ρ (edge ω ξ) ≤ B) (hy : size ρ (edge ω ζ) ≤ B)
    (hm : Mem (ρ+ρ) (ξ-ζ)) (hH : ∀ z ∈ tube ρ, ‖H z‖ ≤ G)
    (hJ : ∀ z ∈ tube ρ, ‖H z-J z‖ ≤ W) :
    let E := size ρ (edge ω ξ-edge ω ζ)
    let X := size ρ (ξ-ζ)
    let p' := (h.P j:ℝ)
    E ≤ invCost*p' * sourceBill M N B G W X E +
      (4*(M*X)*B+1/4*E) + p'⁻¹ * (2 * size (ρ+ρ) (ξ-ζ)) := by
  have x := p.box
  have y := q.box
  have hc := source_sub ω u ξ ζ
  have hz : (edge ω ξ-edge ω ζ) 0 = 0 := by simp [edge_mean]
  have ht := edge_mem ω hm
  rw [← edge_linear] at ht
  have hu := ((a.current_mem x).sub (a.current_mem y)).1
  have hv := ((a.source_mem x).sub (a.source_mem y)).1
  have hd := first_bound h j hp hg hz ht.1 hu hc hv
    (fun z hz => p.source_change q a hx hy hz (hH z hz) (hJ z hz))
  exact hd.trans (add_le_add (add_le_add_right (a.current_change x y hx) _)
    (mul_le_mul_of_nonneg_left ht.2 (by positivity)))

end KAM.III.Flow
