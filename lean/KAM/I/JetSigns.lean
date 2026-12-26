import KAM.I.JetStar

/-! The two negative carrier waves cannot reach either positive endpoint. -/
namespace KAM.I.Jet
open Strip
variable {p : ℤ} {x y u : ℝ} {a : ℝ → Coeffs} {n j : ℕ}

theorem other_spike (hp : 1 < p) (hj : j < n) (h : LowRows (p-1) a j u)
    (k : ℤ) (hk1 : k ≠ 1) (hkp : k ≠ p) :
    Front (p-1) (waveRow p x y a n j k) (j+1) (phase^j) 0 0 := by
  unfold waveRow waveCoeff
  by_cases e : k = -1
  · subst k
    have he := ((Front.low (p-1) (-1) x).cap.product (h.bound hj (-1))).raise
      (show -1+(j:ℤ) < j+1 by omega) (phase^j)
    simpa [pair] using he
  by_cases f : k = -p
  · subst k
    have he := ((Front.high (p-1) (-p) y).cap.product (h.bound hj (-p))).raise
      (show -p-(p-1)+(j:ℤ) < j+1 by omega) (phase^j)
    simpa [pair,hk1,e] using he
  have he : (fun t => conv (spike k (pair p x y t k)) (expCoeff (mode k • a t) 0 n j)) = 0 := by
    funext t i
    simp [spike_conv,pair,hk1,hkp,e,f]
  rw [he]
  exact Front.zero _ _ _

theorem pair_source {T : Finset ℤ} (hp : 1 < p) (ht : 1 ∈ T) (hp' : p ∈ T)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hj : j < n) (h : LowRows (p-1) a j u) :
    Front (p-1) (fun t => composition T (pair p x y t) (a t) n j) (j+1) (phase^j)
      (x*(u^j / j.factorial)) (y*(((p:ℝ)*u)^j / j.factorial)) := by
  have hc := Front.single (T.erase 1) (F := waveRow p x y a n j) p
    (Finset.mem_erase.mpr ⟨hp.ne',hp'⟩) (high_spike hp hy hu hj h)
    (fun k hk he => other_spike hp hj h k (Finset.mem_erase.mp hk).1 he)
  have he := (low_spike hx hu hj h (y := y)).add hc
  rw [add_zero,zero_add] at he
  have hw : (fun t => composition T (pair p x y t) (a t) n j) =
      waveRow p x y a n j 1 + (fun t => ∑ k ∈ T.erase 1, waveRow p x y a n j k t) := by
    funext t
    rw [composition,Finset.sum_apply,← Finset.add_sum_erase _ _ ht]
    rfl
  rw [hw]
  exact he

end KAM.I.Jet
