import KAM.III.BrightPatch
import KAM.III.RationalFastTaylor

/-! A uniform grid and the union of its Taylor partitions. -/
noncomputable section
namespace KAM.III.Bright
open Set Finset

def gridNode (U N i : ℕ) : ℝ := (i:ℝ)*(Cells.step U/(N:ℝ))

theorem gridNode_zero (U N : ℕ) : gridNode U N 0 = 0 := by simp [gridNode]

theorem gridNode_last (U : ℕ) {N : ℕ} (hN : 0 < N) :
    gridNode U N N = Cells.step U := by
  unfold gridNode
  field_simp [show (N:ℝ) ≠ 0 by exact_mod_cast hN.ne']

theorem step_nonneg (U : ℕ) : 0 ≤ Cells.step U := by unfold Cells.step; positivity

theorem gridNode_mono (U N : ℕ) : Monotone (gridNode U N) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
    (div_nonneg (step_nonneg U) (Nat.cast_nonneg N))

theorem gridNode_width (U N i : ℕ) :
    gridNode U N (i+1)-gridNode U N i = Cells.step U/(N:ℝ) := by
  simp only [gridNode,Nat.cast_succ]
  ring

theorem grid_cover {U N : ℕ} (hN : 0 < N) {u : ℝ}
    (hu : u ∈ Ioc (0:ℝ) (Cells.step U)) :
    ∃ i : Fin N, u ∈ Ioc (gridNode U N i.val) (gridNode U N (i.val+1)) := by
  have hex : ∃ k, u ≤ gridNode U N k := ⟨N,(gridNode_last U hN) ▸ hu.2⟩
  let q := Nat.find hex
  have hq : u ≤ gridNode U N q := Nat.find_spec hex
  have hqN : q ≤ N := Nat.find_min' hex ((gridNode_last U hN) ▸ hu.2)
  have hqpos : 0 < q := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,gridNode_zero] at hq
    exact hu.1.not_ge hq
  let i : Fin N := ⟨q-1,by omega⟩
  have hi : i.val+1=q := by dsimp [i]; omega
  refine ⟨i,⟨?_,by rw [hi]; exact hq⟩⟩
  exact lt_of_not_ge (Nat.find_min hex (by dsimp [i]; omega))

theorem grid_patches {P T K M D : ℝ} {U N : ℕ} (f : ℕ → ℝ → ℝ)
    (hN : 0 < N) (hT : 0 < T) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hχ : ∀ x, |deriv χ x| ≤ K)
    (hf : ∀ k ≤ 4, ∀ x, HasDerivAt (f k) (f (k+1) x) x)
    (h₅ : ∀ x, |f 5 x| ≤ D)
    (hwidth : Cells.step U/(N:ℝ) ≤ P^(-0.00193:ℝ)*Cells.step U)
    (hcount : (N:ℝ) ≤ 2*P^(0.00193:ℝ))
    (hrem : D*(Cells.step U/(N:ℝ))^5 ≤ T/4)
    (hHalo : 0 ≤ arcHalo P U)
    (hclose : ∀ u v, |u-v| ≤ arcHalo P U → |f 0 u-f 0 v| ≤ T/4)
    (hreg : Cells.Weight (weight (f 0) T) M) (hM : M ≤ P^(0.519:ℝ))
    (hPpow : 0 ≤ P^(0.00193:ℝ)) :
    Nonempty (Layer P U T (f 0) (weight (f 0) T) M (max 44 (29*K))) := by
  classical
  let a (i : Fin N) := gridNode U N i.val
  let b (i : Fin N) := gridNode U N (i.val+1)
  have hab (i) : a i ≤ b i := gridNode_mono U N (Nat.le_succ _)
  have ha (i) : 0 ≤ a i := (gridNode_zero U N) ▸ gridNode_mono U N (Nat.zero_le i.val)
  have hb (i) : b i ≤ Cells.step U :=
    (gridNode_last U hN) ▸ gridNode_mono U N (Nat.succ_le_of_lt i.isLt)
  have hjet (x) : HasDerivAt (f 0) (f 1 x) x := hf 0 (by norm_num) x
  have hd : Continuous (f 1) :=
    continuous_iff_continuousAt.mpr fun x => (hf 1 (by norm_num) x).continuousAt
  have locate (i) : Nonempty (Patch P U T (a i) (b i) (f 0) (weight (f 0) T) (29*K)) := by
    obtain ⟨p,hp,he,hErr,hE⟩ := fastTaylor_C5 f (hab i) hD (by positivity : 0 ≤ T/4)
      (fun k hk x _ => hf k hk x) (fun x _ => h₅ x) (by
        change D*(gridNode U N (i.val+1)-gridNode U N i.val)^5 ≤ T/4
        rwa [gridNode_width])
    exact patch_exists p (ha i) (hab i) (hb i) hT hK hχ hjet hd hp he hErr hE
      (by positivity) hHalo hclose
  let F (i : Fin N) := Classical.choice (locate i)
  let S := Finset.univ.biUnion fun i => (F i).arcs
  refine ⟨⟨S,hreg,hM,?_,?_,?_,?_,?_,?_⟩⟩
  · have hS : S.card ≤ 22*N := by
      calc
        S.card ≤ ∑ i : Fin N, (F i).arcs.card := card_biUnion_le
        _ ≤ ∑ _ : Fin N, 22 := sum_le_sum fun i _ => (F i).count
        _ = 22*N := by simp [mul_comm]
    have hSc : (S.card:ℝ) ≤ 22*(N:ℝ) := by exact_mod_cast hS
    exact hSc.trans (calc
      22*(N:ℝ) ≤ 22*(2*P^(0.00193:ℝ)) := mul_le_mul_of_nonneg_left hcount (by norm_num)
      _ = 44*P^(0.00193:ℝ) := by ring
      _ ≤ max 44 (29*K)*P^(0.00193:ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hPpow)
  · intro I hI
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hI
    have h := (F i).inside I hi
    refine (show I.right-I.left ≤ b i-a i by linarith [h.1,h.2]).trans ?_
    change gridNode U N (i.val+1)-gridNode U N i.val ≤ _
    rwa [gridNode_width]
  · intro I hI J hJ hne
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hI
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hJ
    rcases lt_trichotomy i j with h|rfl|h
    · have hsep : I.right ≤ J.left := ((F i).inside I hi).2.trans
        ((gridNode_mono U N (Nat.succ_le_of_lt h)).trans ((F j).inside J hj).1)
      exact Set.disjoint_left.mpr fun x hx hy => hy.1.not_ge (hx.2.trans hsep)
    · exact (F i).disjoint I hi J hj hne
    · have hsep : J.right ≤ I.left := ((F j).inside J hj).2.trans
        ((gridNode_mono U N (Nat.succ_le_of_lt h)).trans ((F i).inside I hi).1)
      exact Set.disjoint_left.mpr fun x hx hy => hx.1.not_ge (hy.2.trans hsep)
  · intro u hu hn
    obtain ⟨i,hi⟩ := grid_cover hN hu
    obtain ⟨I,hI,huI⟩ := (F i).covers u hi hn
    exact ⟨I,mem_biUnion.mpr ⟨i,mem_univ _,hI⟩,huI⟩
  · intro I hI
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hI
    exact (F i).collar I hi
  · intro I hI
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hI
    exact ((F i).variation I hi).trans (le_max_right _ _)

end KAM.III.Bright
