import Mathlib.Topology.Algebra.Polynomial
import KAM.III.VariationClamp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots

/-! A variation bound on one local polynomial approximation. The break
points are the real roots of the approximant's derivative. -/
noncomputable section
namespace KAM.III
open Set Finset

def partitionVariation (f : ℝ → ℝ) (n : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, |f (u (i+1))-f (u i)|

theorem partitionVariation_split (f : ℝ → ℝ) (n : ℕ) {u : ℕ → ℝ}
    (hu : Monotone u) (c : ℝ) :
    partitionVariation f n u ≤
      partitionVariation f n (fun i => min c (u i)) +
        partitionVariation f n (fun i => max c (u i)) := by
  unfold partitionVariation
  rw [← sum_add_distrib]
  refine sum_le_sum (fun i _ => ?_)
  have hi := hu (Nat.le_succ i)
  rcases le_or_gt (u (i+1)) c with h|h
  · simp [min_eq_right h,min_eq_right (hi.trans h),max_eq_left h,max_eq_left (hi.trans h)]
  rcases le_or_gt c (u i) with h'|h'
  · simp [min_eq_left h',min_eq_left (h'.trans hi),max_eq_right h',max_eq_right (h'.trans hi)]
  · simp only [min_eq_left h.le,max_eq_right h.le,min_eq_right h'.le,max_eq_left h'.le]
    simpa [add_comm] using abs_sub_le (f (u (i+1))) (f c) (f (u i))

theorem partitionVariation_piecewise {f p : ℝ → ℝ} {D F a₀ b₀ : ℝ} (hD : 0 ≤ D)
    (g : ℝ → ℝ) (hg : Continuous g)
    (hmono : ∀ a b : ℝ, a ≤ b →
      (∀ x ∈ Ioo a b, 0 ≤ g x) → MonotoneOn p (Icc a b))
    (hanti : ∀ a b : ℝ, a ≤ b →
      (∀ x ∈ Ioo a b, g x ≤ 0) → AntitoneOn p (Icc a b))
    (hlocal : ∀ a b : ℝ, a₀ ≤ a → b ≤ b₀ →
      (MonotoneOn p (Icc a b) ∨ AntitoneOn p (Icc a b)) →
      ∀ n : ℕ, ∀ u : ℕ → ℝ, Monotone u → (∀ i, u i ∈ Icc a b) →
        partitionVariation f n u ≤ D+F*(b-a))
    (s : Finset ℝ) {a b : ℝ} (hab : a ≤ b) (ha : a₀ ≤ a) (hb : b ≤ b₀)
    (hs : ∀ x ∈ Ioo a b, g x = 0 → x ∈ s)
    (n : ℕ) (u : ℕ → ℝ) (hu : Monotone u) (hus : ∀ i, u i ∈ Icc a b) :
    partitionVariation f n u ≤ D*(s.card+1)+F*(b-a) := by
  classical

  induction s using Finset.strongInductionOn generalizing a b u with
  | _ s ih =>
    by_cases hcut : ∃ c ∈ s, c ∈ Ioo a b
    · obtain ⟨c,hc,hc'⟩ := hcut
      let sl := s.filter (· < c)
      let sr := s.filter (c < ·)
      have hsl (x : ℝ) (hx : x ∈ Ioo a c) (hgx : g x = 0) : x ∈ sl :=
        mem_filter.mpr ⟨hs x ⟨hx.1,hx.2.trans hc'.2⟩ hgx,hx.2⟩
      have hsr (x : ℝ) (hx : x ∈ Ioo c b) (hgx : g x = 0) : x ∈ sr :=
        mem_filter.mpr ⟨hs x ⟨hc'.1.trans hx.1,hx.2⟩ hgx,hx.1⟩
      have hlsub : sl ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun he =>
        (lt_irrefl c) (mem_filter.mp (show c ∈ sl from he.symm ▸ hc)).2⟩
      have hrsub : sr ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun he =>
        (lt_irrefl c) (mem_filter.mp (show c ∈ sr from he.symm ▸ hc)).2⟩
      have hcar : sl.card + sr.card + 1 ≤ s.card := by
        have hd : Disjoint sl sr := disjoint_left.mpr (by
          intro x hxl hxr
          exact (mem_filter.mp hxl).2.not_ge (mem_filter.mp hxr).2.le)
        have hsub : sl ∪ sr ⊆ s.erase c := by
          intro x hx
          rcases mem_union.mp hx with hx|hx
          · exact mem_erase.mpr ⟨(mem_filter.mp hx).2.ne,(mem_filter.mp hx).1⟩
          · exact mem_erase.mpr ⟨(mem_filter.mp hx).2.ne',(mem_filter.mp hx).1⟩
        have ht := Finset.card_le_card hsub
        rw [card_union_of_disjoint hd,card_erase_of_mem hc] at ht
        have hpos := card_pos.mpr ⟨c,hc⟩
        omega
      have hleft := ih sl hlsub hc'.1.le ha (hc'.2.le.trans hb) hsl (fun i => min c (u i))
        (fun i j hij => min_le_min le_rfl (hu hij))
        (fun i => ⟨le_min hc'.1.le (hus i).1,min_le_left _ _⟩)
      have hright := ih sr hrsub hc'.2.le (ha.trans hc'.1.le) hb hsr (fun i => max c (u i))
        (fun i j hij => max_le_max le_rfl (hu hij))
        (fun i => ⟨le_max_left _ _,max_le hc'.2.le (hus i).2⟩)
      refine (partitionVariation_split f n hu c).trans ((add_le_add hleft hright).trans ?_)
      have hcar' : (sl.card:ℝ)+sr.card+1 ≤ s.card := by exact_mod_cast hcar
      nlinarith [mul_le_mul_of_nonneg_left hcar' hD]
    · have hzero : ∀ x ∈ Ioo a b, g x ≠ 0 := by
        intro x hx he
        exact hcut ⟨x,hs x hx he,hx⟩
      have hm : MonotoneOn p (Icc a b) ∨ AntitoneOn p (Icc a b) := by
        by_contra! hh
        have hx' : ¬ ∀ x ∈ Ioo a b, 0 ≤ g x := fun h => hh.1 (hmono a b hab h)
        have hy' : ¬ ∀ y ∈ Ioo a b, g y ≤ 0 := fun h => hh.2 (hanti a b hab h)
        push Not at hx' hy'
        obtain ⟨x,hx,hxneg⟩ := hx'
        obtain ⟨y,hy,hypos⟩ := hy'
        rcases le_total x y with hxy|hxy
        · obtain ⟨z,hz,hgz⟩ := intermediate_value_Icc hxy hg.continuousOn
            (show 0 ∈ Icc (g x) (g y) from ⟨hxneg.le,hypos.le⟩)
          exact hzero z ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩ hgz
        · obtain ⟨z,hz,hgz⟩ := intermediate_value_Icc' hxy hg.continuousOn
            (show 0 ∈ Icc (g x) (g y) from ⟨hxneg.le,hypos.le⟩)
          exact hzero z ⟨hy.1.trans_le hz.1,hz.2.trans_lt hx.2⟩ hgz
      refine (hlocal a b ha hb hm n u hu hus).trans ?_
      nlinarith [mul_nonneg hD (Nat.cast_nonneg (α := ℝ) s.card)]


theorem polyEval_hasDerivAt (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y => p.eval y) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using! hp.add hq
  | monomial n a =>
    simpa [mul_assoc,Polynomial.derivative_monomial] using (hasDerivAt_pow n x).const_mul a

theorem cutoff_variation_polynomial {a b T E Kx Kq Ke : ℝ} {p : Polynomial ℝ}
    {e : ℝ → ℝ} {w : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hT : 0 ≤ T) (hKx : 0 ≤ Kx) (hKq : 0 ≤ Kq) (hKe : 0 ≤ Ke)
    (he : ∀ x ∈ Icc a b, |e x| ≤ E)
    (hE : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |e x-e y| ≤ Ke*|x-y|)
    (hw : ∀ x ∈ Icc a b, ∀ z, T-E ≤ |z| → w x z = 0)
    (hW : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v z, |v| ≤ T+E → |z| ≤ T+E →
      |w x v-w y z| ≤ Kx*|x-y|+Kq*|v-z|)
    {n : ℕ} {u : ℕ → ℝ} (hum : Monotone u) (hus : ∀ i, u i ∈ Icc a b) :
    partitionVariation (fun x => w x (p.eval x+e x)) n u ≤
      (2*Kq*T)*(p.natDegree+1)+(Kx+Kq*Ke)*(b-a) := by
  classical
  let g := fun x => p.derivative.eval x
  let f := fun x => w x (p.eval x+e x)
  have hmono (l h : ℝ) (_ : l ≤ h) (hpos : ∀ x ∈ Ioo l h, 0 ≤ g x) :
      MonotoneOn (fun x => p.eval x) (Icc l h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) p.continuous.continuousOn
      (fun x _ => (polyEval_hasDerivAt p x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(polyEval_hasDerivAt p x).deriv]
    exact hpos x hx
  have hanti (l h : ℝ) (_ : l ≤ h) (hneg : ∀ x ∈ Ioo l h, g x ≤ 0) :
      AntitoneOn (fun x => p.eval x) (Icc l h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) p.continuous.continuousOn
      (fun x _ => (polyEval_hasDerivAt p x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(polyEval_hasDerivAt p x).deriv]
    exact hneg x hx
  have hlocal (l h : ℝ) (hlo : a ≤ l) (hhi : h ≤ b)
      (hp : MonotoneOn (fun x => p.eval x) (Icc l h) ∨ AntitoneOn (fun x => p.eval x) (Icc l h))
      (m : ℕ) (v : ℕ → ℝ) (hv : Monotone v) (hvs : ∀ i, v i ∈ Icc l h) :
      partitionVariation f m v ≤ 2*Kq*T+(Kx+Kq*Ke)*(h-l) := by
    have hsub : Icc l h ⊆ Icc a b := Icc_subset_Icc hlo hhi
    exact cutoff_variation_monotone hT hKx hKq hKe hp
      (fun x hx => he x (hsub hx))
      (fun x hx y hy => hE x (hsub hx) y (hsub hy))
      (fun x hx => hw x (hsub hx))
      (fun x hx y hy => hW x (hsub hx) y (hsub hy)) hv hvs
  by_cases hzero : p.derivative = 0
  · have hp := hmono a b hab (by simp [g,hzero])
    have ht := hlocal a b le_rfl le_rfl (.inl hp) n u hum hus
    have hh : 0 ≤ (2*Kq*T)*(p.natDegree:ℝ) := by positivity
    exact ht.trans (by linarith)
  · let roots := p.derivative.roots.toFinset
    have hr : roots.card ≤ p.natDegree :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _)))
    have hz (x : ℝ) (_ : x ∈ Ioo a b) (hx : g x = 0) : x ∈ roots :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hzero).mpr hx)
    -- The interval hypotheses are carried by the partition comparison.
    have hresult := partitionVariation_piecewise (f := f) (p := fun x => p.eval x)
      (D := 2*Kq*T) (F := Kx+Kq*Ke) (by positivity) g p.derivative.continuous hmono hanti
      hlocal roots hab le_rfl le_rfl hz n u hum hus
    exact hresult.trans (by gcongr)


theorem partitionVariation_uniform {f : ℝ → ℝ} {a b width D F : ℝ} (hw : 0 < width) (hD : 0 ≤ D)
    (hlocal : ∀ l h : ℝ, a ≤ l → h ≤ b → l ≤ h → h-l ≤ width →
      ∀ n : ℕ, ∀ u : ℕ → ℝ, Monotone u → (∀ i, u i ∈ Icc l h) →
        partitionVariation f n u ≤ D+F*(h-l))
    {k : ℕ} (hab : a ≤ b) (hwidth : b-a ≤ (k:ℝ)*width)
    (n : ℕ) (u : ℕ → ℝ) (hu : Monotone u) (hus : ∀ i, u i ∈ Icc a b) :
    partitionVariation f n u ≤ (k:ℝ)*D+F*(b-a) := by
  have haux (k : ℕ) (l : ℝ) (hl : a ≤ l) (hlb : l ≤ b)
      (hlw : b-l ≤ (k:ℝ)*width) (v : ℕ → ℝ) (hv : Monotone v)
      (hvs : ∀ i, v i ∈ Icc l b) :
      partitionVariation f n v ≤ (k:ℝ)*D+F*(b-l) := by
    induction k generalizing l v with
    | zero =>
      have he : b = l := (by simpa using hlw : b ≤ l).antisymm hlb
      have hv' (i : ℕ) : v i = b := by
        exact (hvs i).2.antisymm (he.symm ▸ (hvs i).1)
      simp [partitionVariation,hv',he]
    | succ k ih =>
      by_cases hshort : b-l ≤ width
      · refine (hlocal l b hl le_rfl hlb hshort n v hv hvs).trans ?_
        have hm := mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr (Nat.succ_pos k) :
          (1:ℝ) ≤ ((k+1:ℕ):ℝ)) hD
        linarith
      · let c := l+width
        have hlc : l ≤ c := by dsimp [c]; linarith
        have hcb : c ≤ b := by dsimp [c]; linarith
        have hc : c-l ≤ width := by dsimp [c]; linarith
        have hrest : b-c ≤ (k:ℝ)*width := by dsimp [c]; push_cast at hlw; linarith
        have hleft := hlocal l c hl hcb hlc hc n (fun i => min c (v i))
          (fun i j hij => min_le_min le_rfl (hv hij))
          (fun i => ⟨le_min hlc (hvs i).1,min_le_left _ _⟩)
        have hright := ih c (hl.trans hlc) hcb hrest (fun i => max c (v i))
          (fun i j hij => max_le_max le_rfl (hv hij))
          (fun i => ⟨le_max_left _ _,max_le hcb (hvs i).2⟩)
        refine (partitionVariation_split f n hv c).trans ((add_le_add hleft hright).trans_eq ?_)
        push_cast
        ring
  exact haux k a le_rfl hab hwidth u hu hus

end KAM.III




