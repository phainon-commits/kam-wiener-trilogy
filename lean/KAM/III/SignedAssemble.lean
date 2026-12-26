import KAM.III.SignedTaylorSplit

noncomputable section
namespace KAM.III
open Finset Set
open scoped ENNReal

theorem sum_int_interval_translate {A : Type*} [AddCommMonoid A] (f : ℤ → A) {i j : ℤ} (h : i ≤ j) :
    (∑ k ∈ range ((j-i).toNat+1), f (i+(k:ℤ))) = ∑ k ∈ Finset.Icc i j, f k := by
  have hj : ((j-i).toNat:ℤ)=j-i := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  refine sum_bij (fun k _ => i+(k:ℤ)) (fun k hk => ?_)
    (fun k _ l _ he => Int.ofNat_inj.mp (add_left_cancel he)) (fun k hk => ?_) (fun _ _ => rfl)
  · have H : (k:ℤ) ≤ ((j-i).toNat:ℤ) := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
    rw [hj] at H
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · have H := Finset.mem_Icc.mp hk
    have H' : ((k-i).toNat:ℤ)=k-i := Int.toNat_of_nonneg (sub_nonneg.mpr H.1)
    refine ⟨(k-i).toNat,mem_range.mpr (Nat.lt_succ_of_le ?_),by omega⟩
    exact_mod_cast (show ((k-i).toNat:ℤ) ≤ ((j-i).toNat:ℤ) by omega)

theorem signed_assemble {s : Finset ℤ} (F dF G dG A w : ℝ → ℝ)
    {l r U X₀ V W P m E Av Wv : ℝ} (hlr : l ≤ r) (hU : 0 < U)
    (hV : 0 < V) (hW : 0 ≤ W) (hP : 1 ≤ P) (hm : 0 ≤ m) (hE : 0 ≤ E)
    (hAv : 0 ≤ Av) (hWv : 0 ≤ Wv)
    (hA : ∀ x ∈ Icc l r, |A x| ≤ 1)
    (hOne : ∀ x ∈ Icc l r, A x ≠ 0 → w x=1)
    (hF : ∀ t, HasDerivAt F (dF t) t)
    (hVa : ∀ (k : ℕ) (v : ℕ → ℝ), Monotone v → (∀ i, v i ∈ Icc l r) →
      partitionVariation A k v ≤ Av)
    (hVw : ∀ (k : ℕ) (v : ℕ → ℝ), Monotone v → (∀ i, v i ∈ Icc l r) →
      partitionVariation w k v ≤ Wv)
    {width T D E₀ E₁ : ℝ} {degree : ℕ} {Q Q₁ : ℝ → ℝ}
    (split : TaylorGridSplit s (fun i => (A ((i:ℝ)/U+X₀):ℂ)*signedWave (F i))
      (fun i => (i:ℝ)/U+X₀) l r width T D degree Q Q₁ E₀ E₁)
    (hG : ∀ p ∈ split.pieces,
      let a := ((split.lo p:ℤ):ℝ)/U+X₀
      let b := ((split.hi p:ℤ):ℝ)/U+X₀
      (∀ x ∈ Icc a b, HasDerivAt G (dG x) x) ∧
        ((∀ x ∈ Icc a b, V ≤ dG x ∧ dG x ≤ W) ∨
          (∀ x ∈ Icc a b, -W ≤ dG x ∧ dG x ≤ -V)))
    (hΦ : ∀ t, t/U+X₀ ∈ Icc l r → w (t/U+X₀) ≠ 0 →
      |dF t-G (t/U+X₀)| ≤ E) :
    let k := (split.pieces.card:ℝ)
    let ε := P^(-m)
    let K := W*(r-l)+2*k
    let e := KAM.II.Packet.unitSlope*(E+W/U)
    ‖∑ i ∈ s, (A ((i:ℝ)/U+X₀):ℂ)*signedWave (F i)‖/U ≤
      (2*k+Av+4*K+2*Wv)/(4*ε*U)+
      e*K*((2+m*Real.log P/Real.log 2)/V+3/(4*ε*U))+
      K*(2*ε/V+1/U)+
      ((r-l)*width+2)*(4*(degree:ℝ)/U+(4*(degree:ℝ)+1)*(2*T/D+1/U)) := by
  let grid := fun t : ℝ => t/U+X₀
  let S := split.pieces
  let a := fun p => grid ((split.lo p:ℤ):ℝ)
  let b := fun p => grid ((split.hi p:ℤ):ℝ)
  let X := fun i : ℤ => (A (grid i):ℂ)*signedWave (F i)
  let Z := fun p => ∑ i ∈ Finset.Icc (split.lo p) (split.hi p), X i
  let e := KAM.II.Packet.unitSlope*(E+W/U)
  have hE' : 0 ≤ e := mul_nonneg (by unfold KAM.II.Packet.unitSlope; positivity)
    (add_nonneg hE (div_nonneg hW hU.le))
  have hg : StrictMono grid := fun _ _ hij => add_lt_add_left ((div_lt_div_iff_of_pos_right hU).2 hij) _
  have ha (p : ℤ×ℕ) (hp : p ∈ S) : l ≤ a p := (split.bounds p hp).1
  have hb (p : ℤ×ℕ) (hp : p ∈ S) : a p ≤ b p :=
    hg.monotone (Int.cast_le.mpr (split.order p hp))
  have hr (p : ℤ×ℕ) (hp : p ∈ S) : b p ≤ r := (split.bounds p hp).2
  have hs (p : ℤ×ℕ) (hp : p ∈ S) (q : ℤ×ℕ) (hq : q ∈ S) (hne : p ≠ q) :
      b p<a q ∨ b q<a p := by
    rcases split.separated p hp q hq hne with H|H
    · exact Or.inl (hg (Int.cast_lt.mpr H))
    · exact Or.inr (hg (Int.cast_lt.mpr H))
  obtain ⟨hAvSum,hAvLocal⟩ := separated_variation_sum A S a b ha hb hr hs hAv hVa
  obtain ⟨hWvSum,hWvLocal⟩ := separated_variation_sum w S a b ha hb hr hs hWv hVw
  have hLocal (p : ℤ×ℕ) (hp : p ∈ S) :
      let ε := P^(-m)
      let K := W*(b p-a p)+2
      ‖Z p‖/U ≤
        (2+(eVariationOn A (Icc (a p) (b p))).toReal+4*K+
          2*(eVariationOn w (Icc (a p) (b p))).toReal)/(4*ε*U)+
        e*K*((2+m*Real.log P/Real.log 2)/V+3/(4*ε*U))+K*(2*ε/V+1/U) := by
    let i := split.lo p
    let j := split.hi p
    let n := (j-i).toNat
    let a' := fun k : ℕ => (A (grid ((i:ℝ)+k)):ℂ)
    let f := fun t : ℝ => F ((i:ℝ)+t)
    let df := fun t : ℝ => dF ((i:ℝ)+t)
    have hij : i ≤ j := split.order p hp
    have hn : (n:ℤ)=j-i := Int.toNat_of_nonneg (sub_nonneg.mpr hij)
    have hnR : (n:ℝ)=(j:ℝ)-i := by exact_mod_cast hn
    have hg' (t : ℝ) : t/U+a p = grid ((i:ℝ)+t) := by dsimp [grid,a,i]; ring
    have hX (k : ℕ) (hk : k ≤ n) : (k:ℝ)/U+a p ∈ Icc (a p) (b p) := by
      rw [hg']
      have h₁ : (i:ℝ) ≤ (i:ℝ)+k := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h₂ : (i:ℝ)+(k:ℝ) ≤ j := by linarith [Nat.cast_le (α := ℝ) |>.mpr hk]
      exact ⟨hg.monotone h₁,hg.monotone h₂⟩
    have hsub : Icc (a p) (b p) ⊆ Icc l r := Icc_subset_Icc (ha p hp) (hr p hp)
    have hd (t : ℝ) : HasDerivAt f (df t) t := by
      have H := (hF ((i:ℝ)+t)).comp t ((hasDerivAt_id t).const_add (i:ℝ))
      change HasDerivAt f (df t*1) t at H
      simpa only [mul_one] using H
    have hA' (k : ℕ) (hk : k ≤ n) : ‖a' k‖ ≤ 1 := by
      dsimp only [a']
      rw [Complex.norm_real,Real.norm_eq_abs,← hg']
      exact hA _ (hsub (hX k hk))
    have hΦ' (t : ℝ) (ht : t/U+a p ∈ Icc (a p) (b p)) (hw : w (t/U+a p) ≠ 0) :
        |df t-G (t/U+a p)| ≤ E := by
      rw [hg'] at ht hw ⊢
      exact hΦ _ (hsub ht) hw
    have hW' (k : ℕ) (hk : k < n) (ha' : a' k ≠ 0) : w ((k:ℝ)/U+a p)=1 := by
      rw [hg']
      refine hOne _ (hsub ?_) (fun H => ha' (by simp [a',H]))
      rw [← hg']
      exact hX k hk.le
    have hsum : ∑ k ∈ range n, ‖a' (k+1)-a' k‖ =
        partitionVariation A n (fun k => (k:ℝ)/U+a p) := by
      unfold partitionVariation
      refine sum_congr rfl fun k _ => ?_
      dsimp only [a']
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hg',hg']
    have hVlocal : ∑ k ∈ range n, ‖a' (k+1)-a' k‖ ≤ (eVariationOn A (Icc (a p) (b p))).toReal := by
      rw [hsum]
      exact partitionVariation_grid
        (h := hAvLocal p hp n) (by
          intro k hk m hm hkm
          exact add_le_add_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkm) hU.le) _) hX
    have H := signed_component_bound G dG f df w a' n (hb p hp) hU hV hW hP hm hE hX hA'
      (hG p hp).1 (hG p hp).2 hd hΦ' hW' hVlocal (hWvLocal p hp)
    have hsum' : ∑ k ∈ range (n+1), a' k*signedWave (f k)=Z p := by
      change (∑ k ∈ range (n+1), a' k*signedWave (f k))=∑ k ∈ Finset.Icc i j, X k
      rw [← sum_int_interval_translate X hij]
      exact sum_congr rfl fun k _ => by simp only [a',f,X,Int.cast_add,Int.cast_natCast]
    rwa [hsum'] at H
  have H := signed_sum_separated_costs S hlr ha hb hr hs hP hm hU hV hW hE' hAvSum hWvSum hLocal
  have hdiscard := split.discarded U hU (fun i j => by ring)
  have hnorm := norm_add_le ((∑ i ∈ s, X i)-∑ p ∈ S, Z p) (∑ p ∈ S, Z p)
  rw [sub_add_cancel] at hnorm
  apply (div_le_div_of_nonneg_right hnorm hU.le).trans
  rw [add_div,add_comm]
  exact add_le_add H hdiscard

end KAM.III
