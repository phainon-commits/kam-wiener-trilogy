import KAM.I.CoeffPositive
import Mathlib.Data.Finset.Prod

open scoped BigOperators
namespace KAM.I.Coeff.Packet

/-- Finite support for terms made of low nodes with label 1 and high nodes
with label p. Each step adds one layer of the ordered forest syntax. -/
noncomputable def candidates (p : ℕ) : ℕ → Finset Packet
  | 0 => { .empty }
  | N+1 => by
    classical
    let old := candidates p N
    exact old ∪ old.image (.node 1) ∪ old.image (.node p) ∪
      (old ×ˢ old).image (fun pr => .cons pr.1 pr.2)

theorem candidates_mono_step (p N : ℕ) :
    candidates p N ⊆ candidates p (N+1) := by
  classical
  intro t ht
  simp only [candidates, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl ht))

theorem candidates_mono (p : ℕ) : Monotone (candidates p) :=
  monotone_nat_of_le_succ (candidates_mono_step p)

theorem leaf_mem (p : ℕ) : Packet.node 1 .empty ∈ candidates p 1 := by
  classical
  simp only [candidates, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨.empty, by simp, rfl⟩)))

theorem leaves_mem (p b : ℕ) : leaves 1 b ∈ candidates p (b+1) := by
  classical
  induction b with
  | zero =>
    apply candidates_mono_step p 0
    simp [leaves, candidates]
  | succ b ih =>
    have leaf : Packet.node 1 .empty ∈ candidates p (b+1) :=
      candidates_mono p (by omega : 1 ≤ b+1) (leaf_mem p)
    simp only [leaves, candidates, Finset.mem_union]
    exact Or.inr (Finset.mem_image.mpr ⟨(.node 1 .empty, leaves 1 b),
      Finset.mem_product.mpr ⟨leaf, ih⟩, rfl⟩)

theorem star_mem (p b : ℕ) :
    Packet.node p (leaves 1 b) ∈ candidates p (b+2) := by
  classical
  simp only [candidates, Finset.mem_union]
  exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨leaves 1 b, leaves_mem p b, rfl⟩))

/-- Filtered positive terms at the output p+b and formal order b+1.
For p>1 this output forces exactly one high label among labels 1 and p. -/
noncomputable def positiveTerms (p b : ℕ) : Finset Packet := by
  classical
  exact (candidates p (2*b+3)).filter
    (fun t => Valid t true ∧ t.degree = b+1 ∧ t.output = p+b)

theorem star_mem_positiveTerms (p b : ℕ) (hp : 0 < p) :
    Packet.node p (leaves 1 b) ∈ positiveTerms p b := by
  classical
  apply Finset.mem_filter.mpr
  exact ⟨candidates_mono p (by omega : b+2 ≤ 2*b+3) (star_mem p b),
    .node hp (leaves_valid 1 b (by decide)), by simp [degree], by simp [output]⟩

/-- The entire finite positive tree sum includes the star, so its modulus
has the explicit lower bound without any star-membership hypothesis. -/
theorem positiveTreeSum_ge_star (A c : ℕ → ℝ) (p b : ℕ) (hp : 0 < p)
    (hA : ∀ n, 0 ≤ A n) (hc : ∀ n, 0 ≤ c n) :
    A (p+b) * c p * (p : ℝ)^b / (b.factorial : ℝ) * (A 1*c 1)^b ≤
      ‖∑ t ∈ positiveTerms p b, t.weight A c‖ := by
  classical
  apply norm_sum_ge_star (positiveTerms p b) id A c p b
      (fun t ht => (Finset.mem_filter.mp ht).2.1)
      (fun t ht => (Finset.mem_filter.mp ht).2.2.1)
      hA hc (.node p (leaves 1 b)) (star_mem_positiveTerms p b hp)
  rfl


/-- Node-label support predicate for the two-wave test. -/
def Supported (p : ℕ) : Packet → Prop
  | .empty => True
  | .cons a b => Supported p a ∧ Supported p b
  | .node k t => (k = 1 ∨ k = p) ∧ Supported p t

def height : Packet → ℕ
  | .empty => 0
  | .cons a b => max a.height b.height + 1
  | .node _ t => t.height + 1

theorem height_bound {t : Packet} {b : Bool} (hv : Valid t b) :
    t.height + (if b then 1 else 0) ≤ 2*t.degree := by
  induction hv with
  | empty => decide
  | @cons a b ha hb ia ib =>
    change a.height + 1 ≤ 2*a.degree at ia
    change b.height + 0 ≤ 2*b.degree at ib
    change max a.height b.height + 1 + 0 ≤ 2*(a.degree+b.degree)
    omega
  | @node k t hk ht ih =>
    change t.height + 0 ≤ 2*t.degree at ih
    change t.height + 1 + 1 ≤ 2*(t.degree+1)
    omega

theorem mem_candidates_of_supported (p : ℕ) (t : Packet) (hs : Supported p t) :
    t ∈ candidates p t.height := by
  classical
  induction t with
  | empty => simp [height, candidates]
  | cons a b ia ib =>
    have h := (show Supported p a ∧ Supported p b from hs)
    have ma := candidates_mono p (le_max_left a.height b.height) (ia h.1)
    have mb := candidates_mono p (le_max_right a.height b.height) (ib h.2)
    simp only [height, candidates, Finset.mem_union]
    exact Or.inr (Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ma,mb⟩, rfl⟩)
  | node k t ih =>
    rcases (show (k = 1 ∨ k = p) ∧ Supported p t from hs) with ⟨hk, ht⟩
    rcases hk with rfl | rfl
    · simp only [height, candidates, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨t,ih ht,rfl⟩)))
    · simp only [height, candidates, Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨t,ih ht,rfl⟩))

theorem full_supported_tree_mem (p b : ℕ) (t : Packet) (hv : Valid t true)
    (hs : Supported p t) (hd : t.degree = b+1) (ho : t.output = p+b) :
    t ∈ positiveTerms p b := by
  classical
  have h := height_bound hv
  simp [hd] at h
  exact Finset.mem_filter.mpr
    ⟨candidates_mono p (by omega : t.height ≤ 2*b+3) (mem_candidates_of_supported p t hs),
      hv, hd, ho⟩


/-- Replace the high carrier p by the output frequency up to the factor
2^b used in the polynomial and cutoff lower tests. -/
theorem positiveTreeSum_output_bound (A c : ℕ → ℝ) (p b : ℕ) (hp : 0 < p)
    (hb : b < p) (hA : ∀ n, 0 ≤ A n) (hc : ∀ n, 0 ≤ c n) :
    A (p+b) * c p * (((p+b : ℕ) : ℝ)/2)^b / (b.factorial : ℝ) * (A 1*c 1)^b ≤
      ‖∑ t ∈ positiveTerms p b, t.weight A c‖ := by
  have hpR : ((p+b : ℕ) : ℝ) ≤ 2*(p : ℝ) := by
    exact_mod_cast (show p+b ≤ 2*p by omega)
  have hhalf : ((p+b : ℕ) : ℝ)/2 ≤ (p : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact hpR
  have hpow := pow_le_pow_left₀
    (by positivity : 0 ≤ ((p+b : ℕ) : ℝ)/2) hhalf b
  refine le_trans ?_ (positiveTreeSum_ge_star A c p b hp hA hc)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg (hA _) (hc _))) (by positivity))
    (pow_nonneg (mul_nonneg (hA _) (hc _)) _)


/-- Membership in the enumerator only creates labels 1 and p. -/
theorem supported_of_mem_candidates (p N : ℕ) (t : Packet)
    (ht : t ∈ candidates p N) : Supported p t := by
  classical
  induction N generalizing t with
  | zero =>
    have e : t = .empty := by simpa [candidates] using ht
    subst t
    trivial
  | succ N ih =>
    simp only [candidates, Finset.mem_union] at ht
    rcases ht with ((old | low) | high) | forests
    · exact ih t old
    · obtain ⟨child, hc, rfl⟩ := Finset.mem_image.mp low
      exact ⟨Or.inl rfl, ih child hc⟩
    · obtain ⟨child, hc, rfl⟩ := Finset.mem_image.mp high
      exact ⟨Or.inr rfl, ih child hc⟩
    · obtain ⟨⟨a,b⟩, h, rfl⟩ := Finset.mem_image.mp forests
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
      exact ⟨ih a ha, ih b hb⟩

/-- Count high nodes as a separate formal input degree. -/
def highCount (p : ℕ) : Packet → ℕ
  | .empty => 0
  | .cons a b => highCount p a + highCount p b
  | .node k t => (if k = p then 1 else 0) + highCount p t

theorem output_eq_degree_high (p : ℕ) (hp : 1 < p) (t : Packet)
    (hs : Supported p t) : t.output = t.degree + (p-1)*highCount p t := by
  induction t with
  | empty => simp [output, degree, highCount]
  | cons a b ia ib =>
    rcases (show Supported p a ∧ Supported p b from hs) with ⟨ha,hb⟩
    simp only [output, degree, highCount, Nat.mul_add, ia ha, ib hb]
    omega
  | node k t ih =>
    rcases (show (k = 1 ∨ k = p) ∧ Supported p t from hs) with ⟨hk, ht⟩
    rcases hk with rfl | rfl
    · have hn : 1 ≠ p := by omega
      simp only [output, degree, highCount, if_neg hn, zero_add, ih ht]
      omega
    · simp [output, degree, highCount, Nat.mul_add, ih ht]
      omega

theorem positiveTerms_one_high (p b : ℕ) (hp : 1 < p) (t : Packet)
    (hm : t ∈ positiveTerms p b) : highCount p t = 1 := by
  classical
  obtain ⟨hmem, _, hd, ho⟩ := Finset.mem_filter.mp hm
  have e := output_eq_degree_high p hp t (supported_of_mem_candidates p _ t hmem)
  rw [hd, ho] at e
  have eqp : (p-1)*highCount p t = (p-1)*1 := by
    suffices (p-1)*highCount p t = p-1 by simpa
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p-1) eqp

end KAM.I.Coeff.Packet
