import KAM.II.EffectiveMachine
import KAM.I.JetSlope

/-! Cost of direct convolution and finite sequences of table updates. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic
open KAM.I Strip
open Wiener (indices)
abbrev Rows := Data → Strip.Seq

structure Batch (W : ℕ) (A : Set ℝ) (M : Store) (K d : ℕ) (f : Rows) : Prop where
  support : ∀ p, Jet.Supported (indices K) (f p)
  entry : ∀ i, Fast W A M d (fun p => f p i)

variable {W K L d e b n : ℕ} {A : Set ℝ} {M M' : Store} {f g : Rows}

theorem count_rows (hw : 2 ≤ W) (hk : K ≤ W^b) :
    (indices K).card ≤ W^(b+2) := by
  rw [Wiener.indices,Int.card_Icc,pow_add]
  have hi : 0 < W^b := pow_pos (by omega) _
  have hh : 4 ≤ W^2 := by nlinarith
  have hm := Nat.mul_le_mul_left (W^b) hh
  omega

theorem Batch.lift (h : Batch W A M K d f) (hm : M ⊆ M') : Batch W A M' K d f :=
  ⟨h.support,fun i => (h.entry i).lift hm⟩

theorem Batch.enlarge (h : Batch W A M K d f) (hk : K ≤ L) : Batch W A M L d f :=
  ⟨fun p i hi => h.support p i (fun h' => hi
    ((Wiener.mem_indices _ _).mpr (((Wiener.mem_indices _ _).mp h').trans hk))), h.entry⟩

theorem Batch.raise (h : Batch W A M K d f) (hw : 2 ≤ W) (he : d ≤ e) :
    Batch W A M K e f := ⟨h.support,fun i => (h.entry i).raise hw he⟩

theorem Batch.add (h : Batch W A M K d f) (k : Batch W A M K e g) (hw : 2 ≤ W) :
    Batch W A M K (max d e + 2) (fun p => f p + g p) :=
  ⟨fun p i hi => by simp [h.support p i hi,k.support p i hi],
    fun i => (h.entry i).op (k.entry i) hw .add⟩

theorem Batch.sub (h : Batch W A M K d f) (k : Batch W A M K e g) (hw : 2 ≤ W) :
    Batch W A M K (max d e + 2) (fun p => f p - g p) :=
  ⟨fun p i hi => by simp [h.support p i hi,k.support p i hi],
    fun i => (h.entry i).op (k.entry i) hw .sub⟩

theorem Batch.scale (h : Batch W A M K d f) {x : Signal} (k : Fast W A M e x)
    (hw : 2 ≤ W) : Batch W A M K (max e d + 2) (fun p => x p • f p) :=
  ⟨fun p i hi => by simp [h.support p i hi], fun i => k.op (h.entry i) hw .mul⟩

theorem Batch.conv (h : Batch W A M K d f) (k : Batch W A M L e g)
    (hw : 2 ≤ W) (hb : K ≤ W^b) :
    Batch W A M (K+L) (b+2+(max d e + 2 + 1)) (fun p => Strip.conv (f p) (g p)) := by
  constructor
  · intro p i hi
    rw [Jet.Slope.conv_sum (h.support p)]
    apply Finset.sum_eq_zero
    intro j hj
    have hl : i-j ∉ indices L := by
      intro he
      have hu : i.natAbs ≤ j.natAbs + (i-j).natAbs := by omega
      exact hi ((Wiener.mem_indices _ _).mpr (hu.trans
        (Nat.add_le_add ((Wiener.mem_indices _ _).mp hj) ((Wiener.mem_indices _ _).mp he))))
    rw [k.support _ _ hl,mul_zero]
  · intro i
    simp only [Jet.Slope.conv_sum (h.support _)]
    exact Fast.sum (f:=fun j p => f p j * g p (i-j)) hw (count_rows hw hb)
      (fun j _ => (h.entry j).op (k.entry (i-j)) hw .mul)

theorem Batch.sum {ι : Type} {s : Finset ι} {a : ι → Rows} (hw : 2 ≤ W)
    (hs : s.card ≤ W^b) (ha : ∀ i ∈ s, Batch W A M K d (a i)) :
    Batch W A M K (b+(d+1)) (fun p => ∑ i ∈ s, a i p) := by
  constructor
  · intro p j hj
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => (ha i hi).support p j hj
  · intro j
    simp only [Finset.sum_apply]
    exact Fast.sum (f:=fun i p => a i p j) hw hs fun i hi => (ha i hi).entry j

theorem Batch.loop (u : ℕ → Rows) (R : ℕ → ℕ)
    (hw : 2 ≤ W) (hn : n ≤ W^e) (hk : ∀ j ≤ n, R j ≤ W^b)
    (start : Batch W A M (R 0) 0 (u 0))
    (step : ∀ j < n, ∀ M' : Store, M ⊆ M' → Batch W A M' (R j) 0 (u j) →
      Batch W A M' (R (j+1)) d (u (j+1))) :
    Batch W A M (R n) (e+(b+2+d)+1) (u n) := by
  have support : ∀ j ≤ n, ∀ p, Jet.Supported (indices (R j)) (u j p) := by
    intro j hj
    have aux : ∀ i ≤ j, Batch W A Set.univ (R i) 0 (u i) := by
      intro i hi
      induction i with
      | zero => exact start.lift (Set.subset_univ _)
      | succ i ih =>
        exact ⟨(step i (by omega) _ (Set.subset_univ _) (ih (by omega))).support,
          fun _ => cheap _ _ (.read (Set.mem_univ _))⟩
    exact (aux j le_rfl).support
  refine ⟨support n le_rfl,?_⟩
  intro i
  have run (l : ℕ) : ∀ j, j+l = n → ∀ M' : Store, M ⊆ M' →
      Batch W A M' (R j) 0 (u j) →
      Cost A M' (l*W^(b+2+d)+1) (fun p => u n p i) := by
    induction l with
    | zero =>
      intro j hj M' _ prev
      rw [Nat.add_zero] at hj
      subst j
      simpa [Fast] using prev.entry i
    | succ l ih =>
      intro j hj M' hM prev
      have next := step j (by omega) M' hM prev
      let x := fun k p => u (j+1) p k
      let M'' := M' ∪ x '' (indices (R (j+1)) : Set ℤ)
      have posted : Batch W A M'' (R (j+1)) 0 (u (j+1)) := by
        refine ⟨next.support,?_⟩
        intro k
        by_cases h : k ∈ indices (R (j+1))
        · exact cheap _ _ (.read (Or.inr ⟨k,h,rfl⟩))
        · simp only [next.support _ k h]
          exact cheap _ _ .zero
      have tail := ih (j+1) (by omega) M'' (fun _ h => Or.inl (hM h)) posted
      have full := Cost.table (indices (R (j+1))) x (fun k _ =>
        (show Cost A M' (W^d) (x k) from next.entry k)) tail
      refine Cost.relax Set.Subset.rfl ?_ full
      have hc := Nat.mul_le_mul_right (W^d) (count_rows hw (hk (j+1) (by omega)))
      rw [← pow_add] at hc
      rw [Nat.succ_mul]
      omega
  refine Cost.relax Set.Subset.rfl ?_ (run n 0 (by omega) M Set.Subset.rfl start)
  have hi := Nat.mul_le_mul_right (W^(b+2+d)) hn
  rw [← pow_add] at hi
  have hu := combine hw (e+(b+2+d)) 0
  simp only [max_eq_left (Nat.zero_le _),pow_zero] at hu
  exact (Nat.add_le_add hi (le_refl 1)).trans hu

end KAM.II.Effective.Arithmetic
