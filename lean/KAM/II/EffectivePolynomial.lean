import KAM.II.EffectiveScalar
import KAM.II.EffectiveCompose
import KAM.II.EffectiveReciprocal

/-! Polynomial schedules for the two finite series. Intermediate convolutions
are evaluated on their full supports, without circular aliasing. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic
open KAM.I Strip
variable {W K d n : ℕ} {A : Set ℝ} {M : Store} {f : Rows}

theorem bands (hw : 2 ≤ W) {a b : ℕ} (h : a ≤ b) : W^a ≤ W^b :=
  Nat.pow_le_pow_right (by omega) h

theorem enlarge_sum (hw : 2 ≤ W) {a b c : ℕ} (ha : a ≤ W^c) (hb : b ≤ W^c) :
    a+b ≤ W^(c+1) := by
  simpa using (Nat.add_le_add ha hb).trans (combine hw c c)

theorem band_mul (hk : K ≤ W^3) (hn : n ≤ W^2) : n*K ≤ W^5 := by
  rw [show (5:ℕ)=2+3 by decide,pow_add]
  exact Nat.mul_le_mul hn hk

theorem Batch.power (hw : 2 ≤ W) (h : Batch W A M K d f) (hk : K ≤ W^3)
    (hn : n ≤ W^2) : Batch W A M (W^5) (d+30) (fun p => Strip.power (f p) n) := by
  have aux := Batch.loop (A:=A) (M:=M) (fun j p => Strip.power (f p) j)
    (fun j => j*K) hw hn (b:=5) (d:=d+20)
    (fun _ hj => band_mul hk (hj.trans hn))
  refine ((aux ?_ ?_).enlarge (band_mul hk hn)).raise hw (by omega)
  · simpa only [Strip.power,Strip.unit] using Batch.unit W (0*K) A M
  · intro j hj M' hM prev
    simp only [Strip.power,Nat.succ_mul]
    exact (prev.conv (h.lift hM) hw (band_mul hk (hj.le.trans hn))).raise hw (by omega)

theorem Batch.geometric (hw : 2 ≤ W) (h : Batch W A M K d f) (hk : K ≤ W^3)
    (hn : n ≤ W^2) : Batch W A M (W^5) (d+30) (fun p => geom (f p) n) := by
  have aux := Batch.loop (A:=A) (M:=M) (fun j p => geom (f p) j)
    (fun j => j*K) hw hn (b:=5) (d:=d+20)
    (fun _ hj => band_mul hk (hj.trans hn))
  refine ((aux ?_ ?_).enlarge (band_mul hk hn)).raise hw (by omega)
  · exact Batch.unit W (0*K) A M
  · intro j hj M' hM prev
    have g := ((h.lift hM).sub (Batch.unit W K A M') hw).conv prev hw hk
    simp only [geom_succ,Nat.succ_mul,show j*K+K = K+j*K by omega]
    exact ((Batch.unit W (K+j*K) A M').sub g hw).raise hw (by omega)

theorem Batch.series (hw : 2 ≤ W) (h : Batch W A M K d f) (hk : K ≤ W^3)
    (hn : n ≤ W^2) : Batch W A M (W^5) (d+36) (fun p => short (f p) n) := by
  have aux (j : ℕ) (hj : j ∈ Finset.range n) :
      Batch W A M (W^5) (d+33) (fun p => expTerm (f p) j) := by
    have he := (Finset.mem_range.mp hj).le.trans hn
    have hc : Fast W A M 3 (fun _ => (j.factorial:ℂ)) := by
      refine Cost.relax Set.Subset.rfl ?_ (.factorial j)
      rw [show (3:ℕ) = 2+1 by decide,pow_succ,mul_comm 2 j]
      exact Nat.mul_le_mul he hw
    exact ((Batch.power hw h hk he).scale (hc.inv hw) hw).raise hw (by omega)
  have hs : (Finset.range n).card ≤ W^2 := by simpa using hn
  exact (Batch.sum (a:=fun j p => expTerm (f p) j) hw hs aux).raise hw (by omega)

theorem Batch.spike {x : Signal} {i : ℤ} (hi : i.natAbs ≤ K)
    (h : Fast W A M d x) : Batch W A M K d (fun p => Strip.spike i (x p)) := by
  constructor
  · intro p j hj
    have he : j ≠ i := by rintro rfl;exact hj ((Wiener.mem_indices _ _).mpr hi)
    simp [Strip.spike,he]
  · intro j
    by_cases he : j = i
    · simpa only [Strip.spike,if_pos he] using h
    · simp only [Strip.spike,if_neg he]
      exact cheap _ _ .zero

theorem Batch.compose {F : Rows} (hw : 2 ≤ W) (h : Batch W A M (W^2) 0 f)
    (hf : ∀ i, Fast W A M d (fun p => F p i)) :
    Batch W A M (W^6) (d+70) (fun p => finiteCompose W (W^2) (F p) (f p)) := by
  have hw' : W ≤ W^1 := by simp
  have aux (i : ℤ) (hi : i ∈ Wiener.indices W) :
      Batch W A M (W^6) (d+66) (fun p => term (W^2) (F p) (f p) i) := by
    have he := (Wiener.mem_indices _ _).mp hi
    have hm := h.scale (mode_cost hw (he.trans hw')) hw
    have hs := Batch.series hw hm (bands hw (by decide)) (le_refl (W^2))
    have hg := (Batch.spike he (hf i)).conv hs hw hw'
    exact (hg.enlarge (enlarge_sum hw (hw'.trans (bands hw (by decide))) le_rfl)).raise hw
      (by omega)
  exact (Batch.sum (a:=fun i p => term (W^2) (F p) (f p) i) hw
    (count_rows hw hw') aux).raise hw (by omega)

end KAM.II.Effective.Arithmetic
