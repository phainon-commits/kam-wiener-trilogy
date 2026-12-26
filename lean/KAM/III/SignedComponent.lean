import KAM.III.SignedSupport
import KAM.III.SignedSecant

noncomputable section
namespace KAM.III
open Finset Set KAM.I.Strip

theorem sum_nat_intIcc {A : Type*} [AddCommMonoid A] (f : ℤ → A) (n : ℕ) :
    (∑ i ∈ range (n+1), f (i:ℤ)) = ∑ i ∈ Finset.Icc (0:ℤ) (n:ℤ), f i := by
  refine sum_bij (fun i _ => (i:ℤ)) (fun i hi => ?_) (fun i _ j _ h => Int.ofNat_inj.mp h)
    (fun j hj => ?_) (fun _ _ => rfl)
  · exact Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _,by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)⟩
  · have h := Finset.mem_Icc.mp hj
    refine ⟨j.toNat,mem_range.mpr ?_,Int.toNat_of_nonneg h.1⟩
    have H : ((j.toNat:ℕ):ℤ) ≤ n := by simpa only [Int.toNat_of_nonneg h.1] using h.2
    exact Nat.lt_succ_of_le (by exact_mod_cast H)

theorem grid_cut_reciprocal_sum (g : ℕ → ℝ) (n : ℕ) (ε : ℝ) :
    (∑ i ∈ range (n+1), ‖cutReciprocal ε (g i)‖) =
      ∑ i ∈ (Finset.Icc (0:ℤ) (n:ℤ)).filter (fun i => ε ≤ err (g i.toNat) 1),
        ‖waveReciprocal (g i.toNat)‖ := by
  classical
  have H := sum_nat_intIcc (fun i => ‖cutReciprocal ε (g i.toNat)‖) n
  simp only [Int.toNat_natCast] at H
  rw [H,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : ε ≤ err (g i.toNat) 1 <;> simp [cutReciprocal,h]

theorem grid_bad_strict_le (g : ℕ → ℝ) (n : ℕ) (ε : ℝ) :
    ((range (n+1)).filter fun i => err (g i) 1 < ε).card ≤
      ((Finset.Icc (0:ℤ) (n:ℤ)).filter fun i => err (g i.toNat) 1 ≤ ε).card := by
  classical
  have h' : (((range (n+1)).filter fun i => err (g i) 1 < ε).card:ℕ) =
      ((Finset.Icc (0:ℤ) (n:ℤ)).filter fun i => err (g i.toNat) 1 < ε).card := by
    rw [Finset.card_eq_sum_ones,Finset.card_eq_sum_ones,sum_filter,sum_filter]
    exact sum_nat_intIcc (fun i => if err (g i.toNat) 1 < ε then 1 else 0) n
  exact h'.le.trans (card_le_card (fun i hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩))

theorem signed_component_bound (G dG F dF w : ℝ → ℝ) (a : ℕ → ℂ) (n : ℕ)
    {l r U V W X₀ P m E Avar Wvar : ℝ}
    (hlr : l ≤ r) (hU : 0 < U) (hV : 0 < V) (hW : 0 ≤ W)
    (hP : 1 ≤ P) (hm : 0 ≤ m) (hE : 0 ≤ E)
    (hX : ∀ i ≤ n, (i:ℝ)/U+X₀ ∈ Icc l r) (ha : ∀ i ≤ n, ‖a i‖ ≤ 1)
    (hG : ∀ x ∈ Icc l r, HasDerivAt G (dG x) x)
    (hD : (∀ x ∈ Icc l r, V ≤ dG x ∧ dG x ≤ W) ∨
      (∀ x ∈ Icc l r, -W ≤ dG x ∧ dG x ≤ -V))
    (hF : ∀ t, HasDerivAt F (dF t) t)
    (hΦ : ∀ t, t/U+X₀ ∈ Icc l r → w (t/U+X₀) ≠ 0 →
      |dF t-G (t/U+X₀)| ≤ E)
    (hOne : ∀ i < n, a i ≠ 0 → w ((i:ℝ)/U+X₀)=1)
    (hAvar : (∑ i ∈ range n, ‖a (i+1)-a i‖) ≤ Avar)
    (hWvar : ∀ (k : ℕ) (x : ℕ → ℝ), Monotone x → (∀ i, x i ∈ Icc l r) →
      partitionVariation w k x ≤ Wvar) :
    let ε := P^(-m)
    let K := W*(r-l)+2
    let e := KAM.II.Packet.unitSlope*(E+W/U)
    ‖∑ i ∈ range (n+1), a i*signedWave (F i)‖/U ≤
      (2+Avar+4*K+2*Wvar)/(4*ε*U) +
      e*K*((2+m*Real.log P/Real.log 2)/V+3/(4*ε*U)) +
      K*(2*ε/V+1/U) := by
  classical
  let ε := P^(-m)
  let K := W*(r-l)+2
  let e := KAM.II.Packet.unitSlope*(E+W/U)
  let X := fun t : ℝ => t/U+X₀
  let g := fun i : ℕ => G (X i)
  let f := fun i : ℕ => F i
  let u := fun i : ℕ => X i
  let s := Finset.Icc (0:ℤ) (n:ℤ)
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hP) _
  have hE' : 0 ≤ e := mul_nonneg (by unfold KAM.II.Packet.unitSlope; positivity)
    (add_nonneg hE (div_nonneg hW hU.le))
  have hc (i : ℤ) (hi : i ∈ s) : (i.toNat:ℝ) = i := by
    exact_mod_cast Int.toNat_of_nonneg (Finset.mem_Icc.mp hi).1
  have hgX (i : ℤ) (hi : i ∈ s) : X i ∈ Icc l r := by
    rw [← hc i hi]
    exact hX i.toNat (by exact_mod_cast (show (i.toNat:ℤ) ≤ n by simpa only [Int.toNat_of_nonneg (Finset.mem_Icc.mp hi).1] using (Finset.mem_Icc.mp hi).2))
  have gp₀ := signed_grid_proxy_of_deriv hU hV hW hgX hG hD
  have gp : GridProxy (fun i => g i.toNat) s U V W := by
    refine ⟨hU,hV,hW,?_,?_⟩
    · intro i hi j hj
      simpa only [g,hc i hi,hc j hj] using gp₀.lower i hi j hj
    · intro i hi j hj
      simpa only [g,hc i hi,hc j hj] using gp₀.upper i hi j hj
  have hxu {t t' : ℝ} (h : t ≤ t') : X t ≤ X t' :=
    add_le_add_left (div_le_div_of_nonneg_right h hU.le) _
  have hu : Monotone u := fun i j hij => hxu (Nat.cast_le.mpr hij)
  have hdiam (i : ℤ) (hi : i ∈ s) (j : ℤ) (hj : j ∈ s) : |(i:ℝ)-j| ≤ U*(r-l) := by
    have H : |X i-X j| ≤ r-l := abs_le.mpr ⟨by linarith [(hgX i hi).1,(hgX j hj).2],
      by linarith [(hgX i hi).2,(hgX j hj).1]⟩
    rwa [show X i-X j=((i:ℝ)-j)/U by dsimp [X]; ring,abs_div,abs_of_pos hU,div_le_iff₀ hU,mul_comm] at H
  have hsec {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hxy : x ≤ y) :
      |G y-G x| ≤ W*(y-x) := by
    have hd' (t : ℝ) (ht : t ∈ Icc x y) : -W ≤ dG t ∧ dG t ≤ W := by
      have h : t ∈ Icc l r := ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
      rcases hD with H|H
      · exact ⟨by linarith [(H t h).1],(H t h).2⟩
      · exact ⟨(H t h).1,by linarith [(H t h).2]⟩
    obtain ⟨h₁,h₂⟩ := signed_secant hxy (fun t ht => hG t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩) hd'
    exact abs_le.mpr ⟨by linarith only [h₁],h₂⟩
  have hQ : MonotoneOn g (Set.Iic n) ∨ AntitoneOn g (Set.Iic n) := by
    rcases hD with H|H
    · left
      intro i hi j hj hij
      obtain ⟨hl,_⟩ := signed_secant (hu hij)
        (fun t ht => hG t ⟨(hX i hi).1.trans ht.1,ht.2.trans (hX j hj).2⟩)
        (fun t ht => H t ⟨(hX i hi).1.trans ht.1,ht.2.trans (hX j hj).2⟩)
      exact sub_nonneg.mp ((mul_nonneg hV.le (sub_nonneg.mpr (hu hij))).trans hl)
    · right
      intro i hi j hj hij
      obtain ⟨_,hr⟩ := signed_secant (hu hij)
        (fun t ht => hG t ⟨(hX i hi).1.trans ht.1,ht.2.trans (hX j hj).2⟩)
        (fun t ht => H t ⟨(hX i hi).1.trans ht.1,ht.2.trans (hX j hj).2⟩)
      exact sub_nonpos.mp (hr.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hV.le)
        (sub_nonneg.mpr (hu hij))))
  have hstep (i : ℕ) (hi : i < n) (hai : a i ≠ 0) (hei : ¬ supportExit a u w i) :
      ‖signedWave (f (i+1))-signedWave (g i)*signedWave (f i)‖ ≤ e := by
    have hΦ' (t : ℝ) (ht : t ∈ Icc (i:ℝ) ((i:ℝ)+1)) : |dF t-g i| ≤ E+W/U := by
      have h₁ := hxu ht.1
      have h₂ : X t ≤ X ((i+1:ℕ):ℝ) := hxu (by exact_mod_cast ht.2)
      have hmX : X t ∈ Icc l r := ⟨(hX i hi.le).1.trans h₁,h₂.trans (hX (i+1) hi).2⟩
      have hw : w (X t) ≠ 0 := fun h => hei ⟨hai,X t,⟨h₁,h₂⟩,h⟩
      have hW' : W*(X t-X i) ≤ W/U := by
        rw [← mul_one_div]
        exact mul_le_mul_of_nonneg_left (by
          rw [show X t-X i=(t-i)/U by dsimp [X]; ring]
          exact div_le_div_of_nonneg_right (by linarith [ht.2]) hU.le) hW
      have he' := abs_sub_le (dF t) (G (X t)) (g i)
      exact he'.trans (add_le_add (hΦ t hmX hw) ((hsec (hX i hi.le) hmX h₁).trans hW'))
    simpa only [f,Nat.cast_add,Nat.cast_one] using
      signedWave_step_defect (fun t _ => hF t) hΦ'
  have hosc := signed_cut_abel a g f n (supportExit a u w) hε hE'
    (mul_nonneg hW (sub_nonneg.mpr hlr)) ha
    (fun i hi j hj => by
      have hi' : (i:ℤ) ∈ s := Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr hi⟩
      have hj' : (j:ℤ) ∈ s := Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr hj⟩
      exact (gp.upper _ hi' _ hj').trans (mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hU).2 ((hdiam _ hi' _ hj').trans_eq (mul_comm _ _))) hW))
    hQ hstep
  have hex := supportExit_charge a u w n hu hX hOne hWvar
  have hmean := gp.mean_reciprocal (sub_nonneg.mpr hlr) hP hm hdiam
  have hbad := gp.near_err_count (sub_nonneg.mpr hlr) hε.le hdiam
  have hbad' : (((range (n+1)).filter fun i => err (g i) 1 < ε).card:ℝ)/U ≤
      K*(2*ε/V+1/U) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (grid_bad_strict_le g n ε)) hU.le).trans hbad
  change ‖∑ i ∈ range (n+1), a i*signedWave (f i)‖/U ≤ _
  refine (div_le_div_of_nonneg_right hosc hU.le).trans ?_
  rw [add_div,add_div,div_div,mul_div_assoc,grid_cut_reciprocal_sum]
  change ((2+_+4*K+2*_)/(4*ε*U)+e*(_/U)+_) ≤
    (2+Avar+4*K+2*Wvar)/(4*ε*U)+e*K*((2+m*Real.log P/Real.log 2)/V+3/(4*ε*U))+
      K*(2*ε/V+1/U)
  refine add_le_add (add_le_add ?_ ?_) hbad'
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add (add_le_add (add_le_add le_rfl hAvar) le_rfl)
      (mul_le_mul_of_nonneg_left hex (by norm_num))
  · exact (mul_le_mul_of_nonneg_left hmean hE').trans_eq (by ring)
end KAM.III
