import KAM.III.FlowDrive

/-! Comparison of actual inputs under a provisional edge bound. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}


def budgetEdge (ω : ℝ) (L : ℕ) (ξ : Strip.Seq) := size (radius L) (edge ω ξ)
def costEdge := edgeCost movement drive
def costSource := forcingCost movement drive

theorem costEdge_pos : 0 < costEdge := edgeCost_pos movement_pos.le drive_pos.le
theorem costSource_pos : 0 < costSource := by
  unfold costSource forcingCost
  have h₁ := drive_pos
  have h₂ := edgeCost_pos movement_pos.le drive_pos.le
  positivity

theorem Stage.check (s : Stage h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) (he : proj K f = proj K g)
    (hs : 1 ≤ S) (ha : Away S (f-g))
    (hx : budgetEdge ω L ξ ≤ 2*limit (h.P (j+1)) t)
    (hy : budgetEdge ω L ζ ≤ 2*limit (h.P (j+1)) t) :
    let u := Relative.prefixLift ω f K
    size (radius L) (edge ω ξ-edge ω ζ) ≤ costEdge*(h.P (j+1):ℝ)*unitStep S f g ∧
    ∀ z ∈ tube (radius L), ‖eval (source ω u ξ-source ω u ζ) z‖ ≤ costSource*unitStep S f g := by
  rw [← window_eq] at hx hy
  have a := s.anchor x.low
  have hx' := x.path s
  have hy' := y.path_at s he
  have hnn := (radius_pos s.Lpos).le
  have hd := x.mem.sub y.mem
  have hw := radius_le s.Lpos
  have hr := hd.1.restrict hw
  have hm := s.charts x y he hs ha
  have hX := ((hd.1.restrict ((le_add_of_nonneg_right hnn).trans hw)).2).trans hm
  have hG (z) (hz : z ∈ tube (radius L)) := x.high_bound s hz
  have hJ := s.high_change x y he hs ha
  have hb := Path.edge_bound h (j+1) (radius_pos s.Lpos) s.guard hx' hy' a hx hy hr.1 hG hJ
  have hp := s.valid.hp
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hr.2.trans hm) (by norm_num : (0:ℝ) ≤ 2)) (inv_nonneg.mpr hp.le)
  obtain ⟨h₁,h₂⟩ := s.valid.absorption (step_nn hs f g) hX (size_nonneg ..)
    (size_nonneg ..) (hb.trans (add_le_add_right hv _))
  exact ⟨h₁,fun z hz => (hx'.source_change hy' a hx hy hz (hG z hz) (hJ z hz)).trans h₂⟩

theorem Stage.rough (s : Stage h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) (he : proj K f = proj K g)
    (hs : 1 ≤ S) (ha : Away S (f-g)) :
    size (radius L) (edge ω ξ-edge ω ζ) ≤ 2*(movement*(h.P (j+1):ℝ)^2*unitStep S f g) := by
  have hm := (x.mem.sub y.mem).1
  have hn := (le_add_of_nonneg_right (radius_pos s.Lpos).le).trans (radius_le s.Lpos)
  have hd := hm.restrict hn
  rw [edge_linear]
  exact (edge_mem ω hd.1).2.trans (mul_le_mul_of_nonneg_left
    (hd.2.trans (s.charts x y he hs ha)) (by norm_num))

theorem edge_triangle (s : Stage h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) :
    budgetEdge ω L ξ ≤ size (radius L) (edge ω ξ-edge ω ζ) + budgetEdge ω L ζ := by
  have h₁ := (edge_mem ω (x.box s).mem).1
  have h₂ := (edge_mem ω (y.box s).mem).1
  have he := ((h₁.sub h₂).1.add h₂).2
  rw [sub_add_cancel] at he
  exact he

end KAM.III.Flow
