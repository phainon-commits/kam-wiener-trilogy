import KAM.II.EffectiveOps

/-! One full table update including the two mean corrections. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic
open KAM.I Strip Newton
variable {W d : ℕ} {A : Set ℝ} {M : Store} {u v F : Rows}

theorem Batch.adjust (hw : 2 ≤ W)
    (h : Batch W A M (W^7) 56 u) (g : Batch W A M (W^7) (d+100) v) :
    Batch W A M (W^8) (d+125) (fun p => adjusted (u p) (v p)) := by
  have a := h.conv g hw (le_refl (W^7))
  have b := ((a.entry 0).neg hw).op (h.entry 0) hw .div
  have z := (h.scale b hw).enlarge (Nat.le_add_right (W^7) (W^7))
  exact ((a.add z hw).enlarge (enlarge_sum hw (le_refl (W^7)) le_rfl)).raise hw (by omega)

theorem Batch.center (hw : 2 ≤ W)
    (h : Batch W A M (W^8) 16 u) (g : Batch W A M (W^8) (d+127) v) :
    Batch W A M (W^9) (d+150) (fun p => centeredProduct (u p) (v p)) := by
  have a := h.conv g hw (le_refl (W^8))
  have z := (h.scale (a.entry 0) hw).enlarge (Nat.le_add_right (W^8) (W^8))
  exact ((a.sub z hw).enlarge (enlarge_sum hw (le_refl (W^8)) le_rfl)).raise hw (by omega)

theorem Batch.advance (hw : 2 ≤ W) (hm : Knows M)
    (h : Batch W A M (W^2) 0 u) (hf : ∀ i, Fast W A M d (fun p => F p i)) :
    Batch W A M (W^2) (d+152) (fun p => Effective.advance p.ω W (W^2) (W^2) (F p) (u p)) := by
  have hb := Batch.geometric hw (Batch.jacobi hw h hm) (le_refl (W^3)) (le_refl (W^2))
  have hs := Batch.slope hw h
  have hc := Batch.compose (F:=F) hw h hf
  have he := (Batch.second hw h hm).enlarge (bands hw (by decide : 2 ≤ 6))
  have hr := hc.sub he hw
  have hz := (((hs.enlarge (bands hw (by decide : 2 ≤ 6))).conv hr hw
    (le_refl (W^6))).enlarge (enlarge_sum hw (le_refl (W^6)) le_rfl))
  have h₁ := Batch.minus hw hz (le_refl (W^7)) hm
  have h₂ := Batch.adjust (d:=d) hw (hb.enlarge (bands hw (by decide : 5 ≤ 7)))
    (h₁.raise hw (by omega))
  have h₃ := Batch.solve hw h₂ (le_refl (W^8)) (rotation hw hm)
  have h₄ := Batch.center (d:=d) hw (hs.enlarge (bands hw (by decide : 2 ≤ 8)))
    (h₃.raise hw (by omega))
  exact (((h.enlarge (bands hw (by decide : 2 ≤ 9))).add h₄ hw).project (W^2)).raise hw
    (by omega)

end KAM.II.Effective.Arithmetic
