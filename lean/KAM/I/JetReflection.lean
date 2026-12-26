import KAM.I.JetTriangular

/-! Reality of every formal coefficient for real data. -/
noncomputable section
namespace KAM.I.Jet
open Strip
open scoped ComplexConjugate

theorem reflect_eq {u : Seq} : reflect u = u ↔ RealSeq u := by
  constructor
  · intro h k
    simpa [reflect] using (congrFun h (-k)).symm
  · intro h
    funext i
    simp [reflect,h i]

theorem reflect_conv (u v : Seq) : reflect (conv u v) = conv (reflect u) (reflect v) := by
  funext k
  unfold reflect conv
  rw [Complex.conj_tsum,← (Equiv.neg ℤ).tsum_eq (fun i => conj (u i*v (-k-i)))]
  apply tsum_congr
  intro i
  simp only [Equiv.neg_apply,map_mul,neg_sub,sub_neg_eq_add,neg_add_eq_sub]

theorem reflect_spike (k : ℤ) (c : ℂ) :
    reflect (spike k c) = spike (-k) (conj c) := by
  funext i
  by_cases hi : i = -k <;> simp [reflect,spike,neg_eq_iff_eq_neg,hi]

theorem reflect_sum {ι : Type*} (s : Finset ι) (a : ι → Seq) :
    reflect (∑ i ∈ s, a i) = ∑ i ∈ s, reflect (a i) := by
  funext i
  simp [reflect,Finset.sum_apply]

theorem reflect_expCoeff {a b : Coeffs} (h : ∀ i, reflect (a i) = b i) (d n j : ℕ) :
    reflect (expCoeff a d n j) = expCoeff b d n j := by
  induction n generalizing d j with
  | zero =>
    change reflect 0 = 0
    funext i
    simp [reflect]
  | succ n ih =>
    cases j with
    | zero =>
      change reflect (spike 0 ((d.factorial:ℂ)⁻¹)) = spike 0 _
      simp [reflect_spike]
    | succ j =>
      change reflect (mulCoeff (shift a) (expCoeff a (d+1) n) j) =
        mulCoeff (shift b) (expCoeff b (d+1) n) j
      rw [mulCoeff,mulCoeff,reflect_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [reflect_conv,shift,shift,h,ih]

theorem reflect_waveCoeff {f : Seq} {a : Coeffs} (hf : RealSeq f)
    (ha : ∀ j, RealSeq (a j)) (n : ℕ) (k : ℤ) (j : ℕ) :
    reflect (waveCoeff f a n k j) = waveCoeff f a n (-k) j := by
  have h (i : ℕ) : reflect ((mode k • a) i) = (mode (-k) • a) i := by
    funext p
    simp [reflect,mode,ha i p,map_ofNat]
  rw [waveCoeff,waveCoeff,reflect_conv,reflect_spike,reflect_expCoeff h,hf]

theorem real_composition {f : Seq} {a : Coeffs} {s : Finset ℤ}
    (hf : RealSeq f) (ha : ∀ j, RealSeq (a j)) (hs : ∀ k ∈ s, -k ∈ s)
    (n j : ℕ) : RealSeq (composition s f a n j) := by
  rw [← reflect_eq,composition,Finset.sum_apply,reflect_sum]
  apply Finset.sum_bij (fun k _ => -k) hs
  · intro i _ k _ he
    exact neg_injective he
  · exact fun k hk => ⟨-k,hs k hk,neg_neg k⟩
  · intro k _
    exact reflect_waveCoeff hf ha n k j

theorem divisor_conj (ω : ℝ) (i : ℤ) : divisor ω (-i) = conj (divisor ω i) := by
  have he (x : ℝ) : wave (-i) x = conj (wave i x) := by
    simp only [wave,← Complex.exp_conj,map_mul,mode,Complex.conj_ofReal,
      Complex.conj_I,Int.cast_neg,mul_neg,Complex.ofReal_neg,neg_mul]
  unfold divisor
  rw [show -(ω:ℂ) = ((-ω:ℝ):ℂ) by simp,he,he,map_sub,map_add,map_ofNat]

theorem iterate_real (ω : ℝ) {f : Seq} {s : Finset ℤ}
    (hf : RealSeq f) (hs : ∀ k ∈ s, -k ∈ s) (n m j : ℕ) :
    RealSeq (iterate ω s f n m j) := by
  induction m generalizing j with
  | zero => intro i; simp [iterate]
  | succ m ih =>
    cases j with
    | zero => intro i; simp [iterate,update]
    | succ j =>
      intro i
      have hr := real_composition hf ih hs n j i
      by_cases hi : i = 0 <;> simp [iterate,update,Coeff.invertOffZero,hr,divisor_conj,hi]

end KAM.I.Jet
