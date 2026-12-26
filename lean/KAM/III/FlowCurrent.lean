import KAM.III.FlowLayers

/-! A full and an off-lattice estimate for the current between any two finite inputs. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}


def costCurrent := 1+4*costEdge
theorem costCurrent_pos : 0 < costCurrent := by
  unfold costCurrent; have := costEdge_pos; positivity

theorem Stage.full_current (s : Stage h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) (he : proj K f = proj K g)
    (hs : 1 ≤ S) (ha : Away S (f-g)) :
    let u := Relative.prefixLift ω f K
    let Z := current ω u ξ-current ω u ζ
    Mem (radius L) Z ∧
    size (radius L) Z ≤ costCurrent*(h.P (j+1):ℝ)*unitStep S f g := by
  let p := (h.P (j+1):ℝ)
  let u := Relative.prefixLift ω f K
  let B := window movement drive p t
  let w := unitStep S f g
  let ρ := radius L
  have hB : 0 ≤ B := s.valid.hB
  have hp : 0 < p := s.valid.hp
  have hw : 0 ≤ w := step_nn hs f g
  have a := s.anchor x.low
  have a₁ := x.box s
  have a₂ := y.box s
  have hX := ((x.mem.sub y.mem).1.restrict ((le_add_of_nonneg_right a₁.nn).trans
    (radius_le s.Lpos))).2.trans (s.charts x y he hs ha)
  have hm := s.valid.hM
  have h₀ : size ρ (pair ω u ξ-pair ω u ζ)*size ρ (Flow.edge ω ξ) ≤ p*w := by
    have hk : size ρ (Flow.edge ω ξ) ≤ B := (s.edge x).trans
      (by rw [show B = 2*limit p t from window_eq p t]; linarith [limit_pos hp s.ht])
    have h₁ := (a.pair_change a₁ a₂).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hX hm) (by norm_num))
    have h₂ := mul_le_mul h₁ hk (size_nonneg ..) ((size_nonneg ..).trans h₁)
    have h₃ := mul_le_of_le_one_left (mul_nonneg hp.le hw) s.valid.drift
    exact h₂.trans (le_trans (le_of_eq (by unfold B w p; ring :
      4*(rate (h.P (j+1))*(movement*(h.P (j+1):ℝ)^2*unitStep S f g))*B =
        4*rate (h.P (j+1))*movement*(h.P (j+1):ℝ)*window movement drive (h.P (j+1)) t*(p*w))) h₃)
  have h₄ := (s.compare x y he hs ha).1
  have h₅ := mul_le_mul (a.pair_bound a₂).2.2 h₄ (size_nonneg ..) (by norm_num)
  have hm := size_diff_prod a₁.nn (a.pair_bound a₁).1 (edge_mem ω a₁.mem).1
    (a.pair_bound a₂).1 (edge_mem ω a₂.mem).1
  exact ⟨((a.current_mem a₁).sub (a.current_mem a₂)).1,
    hm.trans ((add_le_add h₀ h₅).trans_eq (by unfold costCurrent p w; ring))⟩

def c₁ : ℝ := 1/16384
def reach (L : ℕ) := c₁/L
theorem c₁_pos : 0 < c₁ := by norm_num [c₁]
theorem reach_pos (hn : 0 < n) : 0 < reach n := div_pos c₁_pos (Nat.cast_pos.mpr hn)
theorem reach_anti (hn : 0 < n) (hl : n ≤ L) : reach L ≤ reach n :=
  div_le_div_of_nonneg_left c₁_pos.le (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hl)
theorem radius_eq (n : ℕ) : radius n = 4*reach n := by
  unfold radius Slow.width reach c₁; ring

def costOff := Lattice.offCost c₁ * costSource
theorem costOff_pos : 0 < costOff := mul_pos (Lattice.offCost_pos c₁_pos) costSource_pos

theorem Stage.off_current (s : Stage h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) (he : proj K f = proj K g)
    (hs : 1 ≤ S) (ha : Away S (f-g)) (hu : 8*h.U (j+1) < h.P (j+1)) :
    let u := Relative.prefixLift ω f K
    let Z := (Lattice.off (h.U (j+1))).indicator (current ω u ξ-current ω u ζ)
    Mem (2*reach L) Z ∧ size (2*reach L) Z ≤
      costOff*((h.U (j+1):ℝ)+L)*unitStep S f g := by
  let U := h.U (j+1)
  have hu' : 0 < U := SparsePairs.den_pos hw _
  let w : Window ω (U-1) := ⟨CF.pair hw (h.index (j+1)),show U ≤ 8*(U-1+1) by omega,
    show 8*(U-1+1) < h.P (j+1) by rw [Nat.sub_add_cancel hu']; exact hu,hw,_,rfl⟩
  have hb : 8*(w.P:ℝ) ≤ w.Q := by exact_mod_cast hu.le
  have a := s.anchor x.low
  have hm := ((a.source_mem (x.box s)).sub (a.source_mem (y.box s))).1
  have ht := energy_open (radius_pos s.Lpos) (fun _ _ hr => (hm.restrict hr.le).1)
    (fun z hz => (s.compare x y he hs ha).2 z hz.le)
  have hZ := Lattice.off_current h hb s.Lpos s.hi c₁_pos
    (show c₁/L ≤ 2*reach L from by change reach L ≤ _; linarith [reach_pos s.Lpos])
    ht (source_sub ..)
  rw [show radius L-2*reach L = 2*reach L by rw [radius_eq]; ring] at hZ
  exact ⟨hZ.1,hZ.2.trans_eq (by change Lattice.offCost c₁*((U:ℝ)+L)*_ = _; unfold costOff U; ring)⟩

end KAM.III.Flow
