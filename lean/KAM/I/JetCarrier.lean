import KAM.I.JetExpFront

/-! The low and high carrier spikes. Wrong signs give strict frequency
inequalities, so their phases need not be compared. -/
namespace KAM.I.Jet
open Strip

theorem Top.raise {a : Seq} {m n : ℤ} {Z : ℂ} {x : ℝ}
    (h : Top a m Z x) (hn : m < n) (W : ℂ) : Top a n W 0 :=
  ⟨fun i hi => h.1 i (hn.trans hi),0,le_rfl,by rw [h.1 n hn]; simp⟩

theorem Front.raise {r m n : ℤ} {F : Family} {Z : ℂ} {x y : ℝ}
    (h : Front r F m Z x y) (hn : m < n) (W : ℂ) : Front r F n W 0 0 := by
  obtain ⟨d,hd,a,b⟩ := h
  exact ⟨d,hd,a.raise hn W,b.raise (by omega) W⟩

theorem Front.low (r k : ℤ) (x : ℝ) :
    Front r (fun _ => spike k (x:ℂ)) k 1 x 0 :=
  ⟨0,Slope.const (FiniteModes.spike_finite _ _),
    by simpa using Top.spike k 1 x,Top.zero _ _⟩

theorem Front.high (r k : ℤ) (y : ℝ) :
    Front r (fun t => spike k ((t:ℂ)*y)) (k-r) 1 0 y := by
  refine ⟨spike k (y:ℂ),?_,?_,?_⟩
  · refine ⟨⟨{k},?_,?_⟩,?_⟩
    · intro t i hi
      simp [spike,show i ≠ k by simpa using hi]
    · intro i hi
      simp [spike,show i ≠ k by simpa using hi]
    · intro i
      by_cases hi : i = k
      · subst i
        simpa [spike] using (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const (y:ℂ)
      · simpa [spike,hi] using hasDerivAt_const (0:ℝ) (0:ℂ)
  · have he : spike k ((↑(0:ℝ):ℂ)*y) = 0 := by funext i; simp [spike]
    change Top (spike k ((↑(0:ℝ):ℂ)*y)) _ _ _
    rw [he]
    exact Top.zero _ _
  · simpa using Top.spike k 1 y

theorem Front.lowTerm {r k j : ℤ} {F : Family} {Z : ℂ} {x u : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (h : Front r F j Z u 0) :
    Front r (fun t => conv (spike k (x:ℂ)) (F t)) (k+j) Z (x*u) 0 := by
  simpa only [one_mul,zero_mul,mul_zero,zero_add] using
    (Front.low r k x).product h hx le_rfl hu le_rfl

theorem Front.highTerm {r k j : ℤ} {F : Family} {Z : ℂ} {x u : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (h : Front r F j Z u 0) :
    Front r (fun t => conv (spike k ((t:ℂ)*x)) (F t)) (k-r+j) Z 0 (x*u) := by
  simpa only [one_mul,zero_mul,mul_zero,add_zero] using
    (Front.high r k x).product h le_rfl hx hu le_rfl

end KAM.I.Jet
