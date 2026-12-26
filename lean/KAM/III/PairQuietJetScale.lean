import KAM.III.PairQuietJets

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Flow KAM.III.Slow Filter
open Wiener (X proj)

def flowWidth (n : ℕ) := Relative.narrow (8*n)

theorem flowWidth_pos {n : ℕ} (hn : 0 < n) : 0 < flowWidth n := by
  unfold flowWidth Relative.narrow
  positivity

theorem flowWidth_anti {n m : ℕ} (hn : 0 < n) (h : n ≤ m) : flowWidth m ≤ flowWidth n := by
  unfold flowWidth Relative.narrow
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (Nat.cast_le.mpr (Nat.mul_le_mul_left 8 h))

theorem jet_on_flow_radius {u : Seq} {n : ℕ} (hn : 0 < n)
    (hu : Mem (Flow.radius n) u) {d : ℕ} (hd : d ≤ 7) :
    Mem (flowWidth n) (jet d u) ∧ size (flowWidth n) (jet d u) ≤
      (32768*(n:ℝ))^d * size (Flow.radius n) u := by
  have he : Slow.width (8*n) = Flow.radius n := by
    unfold Flow.radius Slow.width
    push_cast
    ring
  have hm := Relative.jet_on_width (show 0 < 8*n by omega) (he.symm ▸ hu) hd
  simpa only [he,flowWidth,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,
    show (4096:ℝ)*8=32768 by norm_num] using hm

end KAM.III.History
