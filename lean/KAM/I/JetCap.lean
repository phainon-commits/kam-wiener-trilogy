import KAM.I.JetCarrier

/-! A phase-free bound for the two negative exponential factors. -/
namespace KAM.I.Jet
open Strip

def Below (a : Seq) (m : ℤ) : Prop := ∀ i, m < i → a i = 0

def Cap (r : ℤ) (F : Family) (m : ℤ) : Prop :=
  ∃ d, Slope F d ∧ Below (F 0) m ∧ Below d (m+r)

variable {F G : Family} {m n r : ℤ} {a b : Seq} {Z : ℂ} {x y : ℝ}

theorem Front.cap (h : Front r F m Z x y) : Cap r F m := by
  obtain ⟨d,hd,h1,h2⟩ := h
  exact ⟨d,hd,h1.1,h2.1⟩

theorem Cap.raise (h : Cap r F m) (hn : m < n) (W : ℂ) : Front r F n W 0 0 := by
  obtain ⟨d,hd,h1,h2⟩ := h
  exact ⟨d,hd,⟨fun i hi => h1 i (by omega),0,le_rfl,by rw [h1 n hn]; simp⟩,
    ⟨fun i hi => h2 i (by omega),0,le_rfl,by rw [h2 _ (by omega)]; simp⟩⟩

theorem Below.product (h : Below a m) (g : Below b n) : Below (conv a b) (m+n) := by
  intro k hk
  have he : (fun i => a i*b (k-i)) = fun _ : ℤ => (0:ℂ) := by
    funext i
    by_cases hi : m < i
    · rw [h i hi,zero_mul]
    · rw [g _ (by omega),mul_zero]
  rw [conv,he,tsum_zero]

namespace Cap

theorem product (h : Cap r F m) (g : Cap r G n) :
    Cap r (fun t => conv (F t) (G t)) (m+n) := by
  obtain ⟨d,hd,h1,h2⟩ := h
  obtain ⟨e,he,g1,g2⟩ := g
  refine ⟨_,hd.product he,h1.product g1,?_⟩
  intro i hi
  rw [Pi.add_apply,h2.product g1 i (by omega),h1.product g2 i (by omega),zero_add]

theorem scale (h : Cap r F m) (w : ℂ) : Cap r (fun t => w • F t) m := by
  obtain ⟨d,hd,h1,h2⟩ := h
  exact ⟨_,hd.scale w,fun i hi => by simp [h1 i hi],fun i hi => by simp [h2 i hi]⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Family}
    (h : ∀ i ∈ s, Cap r (F i) m) : Cap r (fun t => ∑ i ∈ s, F i t) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Front.zero r m 1).cap
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    obtain ⟨d,hd,h1,h2⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨e,he,g1,g2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨_,hd.add he,fun j hj => by simp [h1 j hj,g1 j hj],
      fun j hj => by simp [h2 j hj,g2 j hj]⟩

theorem exp {a : ℝ → Coeffs} {n j : ℕ} (hj : j < n) (d : ℕ)
    (h : ∀ i : ℕ, i < j → Cap r (fun t => a t (i+1)) (i+1)) :
    Cap r (fun t => expCoeff (a t) d n j) j := by
  induction n generalizing j d with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      change Cap r (fun _ => spike 0 (d.factorial:ℂ)⁻¹) 0
      simpa using (Front.low r 0 (d.factorial:ℝ)⁻¹).cap
    | succ j =>
      let F (i : ℕ) (t : ℝ) := conv (a t (i+1)) (expCoeff (a t) (d+1) n (j-i))
      change Cap r (fun t => ∑ i ∈ Finset.range (j+1), F i t) _
      apply sum (F := F)
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hp := (h i hi').product (ih (j := j-i) (by omega) (d+1)
        (fun k hk => h k (by omega)))
      rw [show (i:ℤ)+1+↑(j-i:ℕ) = ↑(j+1:ℕ) by omega] at hp
      exact hp

end Cap
end KAM.I.Jet
