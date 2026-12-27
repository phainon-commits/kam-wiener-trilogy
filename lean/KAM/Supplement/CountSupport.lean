import KAM.Supplement.CountMin

/-! Exact observed support implications for both counting conventions. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


variable {s m n : ℕ} {a : CountRange}

theorem band_zero (m : ℕ) : band m 0 := by intro j _; simp

theorem avoid_zero (P : ℕ) : avoid P 0 := by intro j _; simp

theorem early_zero (P m : ℕ) : early P m 0 := ⟨band_zero _,avoid_zero _⟩

theorem few_zero (P s : ℕ) : few P s 0 := by
  refine ⟨⟨∅,by simp,by simp⟩,?_⟩
  unfold low
  rw [map_zero]
  exact KAM.II.sparse_zero _

theorem counted_zero (a : CountRange) (P m n : ℕ) : counted a P m n 0 := by
  refine ⟨early_zero P m,?_⟩
  cases a
  · exact KAM.II.sparse_zero _
  · simp only [low,map_zero]
    exact KAM.II.sparse_zero _

theorem count_sparse_mono (h : Sparse n G) (hn : n ≤ s) : Sparse s G := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS.trans hn,hs⟩

theorem count_sparse_low (P : ℕ) (h : Sparse n G) : low P n G := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,?_⟩
  intro j hj he
  apply hs j hj
  contrapose! he
  simp [Wiener.proj_apply,he]

theorem counted.of_sparse (a : CountRange) (he : early P m G) (hg : Sparse n G)
    (hn : n ≤ s) : counted a P m s G := by
  have hh := count_sparse_mono hg hn
  refine ⟨he,?_⟩
  cases a
  · exact hh
  · exact count_sparse_low P hh

theorem counted.low_support (h : counted a P m n G) : low P n G := by
  cases a
  · exact count_sparse_low P h.2
  · exact h.2

theorem avoid_lattice_zero (ha : avoid P G) : lattice P 0 G := by
  refine ⟨∅,le_rfl,?_⟩
  intro j hj hh
  exact (hh (ha j (by exact_mod_cast hj.ne'))).elim

theorem counted.few_zero (h : counted a P m n G)
    (hn : n ≤ ⌊(10⁻¹ : ℝ)^6 * log P⌋₊) : few P 0 G :=
  ⟨avoid_lattice_zero h.1.2,count_sparse_mono h.low_support hn⟩

theorem count_proj_band (hg : proj N G = G) : band N G := by
  intro i hi
  rw [← hg, Wiener.proj_apply,if_neg (not_le.mpr hi)]

theorem count_band_mono (hg : band m G) (h : m ≤ n) : band n G :=
  fun k hk => hg k (h.trans_lt hk)

theorem count_before (hp : 0 < P) (hg : band (P-1) G) : avoid P G := by
  intro k hk
  apply hg
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact (Nat.sub_lt hp (by norm_num)).trans_le
    (Nat.le_mul_of_pos_left P (Int.natAbs_pos.mpr hk))

theorem count_proj_early (hp : 0 < P) (hb : band (P-1) G) : early P (P-1) G :=
  ⟨hb,count_before hp hb⟩

end KAM.Supplement
