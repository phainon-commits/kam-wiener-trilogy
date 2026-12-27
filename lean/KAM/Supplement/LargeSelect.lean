import KAM.Supplement.LargeClip

/-! The retained modes belong either to the sparse low block or to the
sparse physical lattice. No condition on the hidden tail is used. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

def slopeLow (P : ℕ) := ⌊(P:ℝ) ^ (0.8:ℝ)⌋₊
def slopeCount (P : ℕ) := ⌊(10⁻¹ : ℝ)^6 * Real.log P⌋₊
def slopeDegree (P : ℕ) (edge : Bool) :=
  ⌊(P:ℝ) ^ (if edge then (0.48:ℝ) else (1.03:ℝ))⌋₊

def retainSlope (P : ℕ) (edge : Bool) (q : ℕ) : Prop :=
  q ≤ slopeDegree P edge ∧ (q ≤ slopeLow P ∨ P ∣ q)

theorem retain_sparse {P s : ℕ} {G : X} (hg : few P s G) (edge : Bool) :
    ∃ S : Finset ℕ, S.card ≤ slopeCount P + s ∧
      ∀ q : ℕ, 0 < q → retainSlope P edge q → G.val (q:ℤ) ≠ 0 → q ∈ S := by
  obtain ⟨⟨T,hT,ht⟩,S,hS,hs⟩ := hg
  refine ⟨S ∪ (T.image (fun j => j*P)),
    (Finset.card_union_le _ _).trans (add_le_add hS (Finset.card_image_le.trans hT)), ?_⟩
  rintro q hq ⟨_,hl|hm⟩ hn
  · apply Finset.mem_union_left
    apply hs q hq
    unfold slopeLow at hl
    rw [Wiener.proj_apply,Int.natAbs_natCast,if_pos hl]
    exact hn
  · obtain ⟨k,rfl⟩ := hm
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨k,ht k (Nat.pos_of_mul_pos_left hq) ?_,Nat.mul_comm _ _⟩
    rwa [Nat.cast_mul,mul_comm] at hn

theorem retain_count {P : ℕ} (hP : 0 < P) (s : ℕ) :
    ((slopeCount P + s : ℕ):ℝ) ≤ 0.000001 * log P + s := by
  rw [Nat.cast_add]
  apply add_le_add_left
  have hh := Real.log_nonneg (Nat.one_le_cast.mpr hP)
  unfold slopeCount
  rw [show (10⁻¹ : ℝ)^6 = 0.000001 by norm_num]
  exact Nat.floor_le (by positivity)

lemma retain_degree (P : ℕ) (edge : Bool) :
    (slopeDegree P edge:ℝ) ≤
      (P:ℝ)^(if edge then (0.48:ℝ) else (1.03:ℝ)) :=
  Nat.floor_le (Real.rpow_nonneg (by positivity) _)

theorem retain_norm {P s : ℕ} {G : X} (hg : few P s G) (edge : Bool)
    (ω : ℝ) {N : ℕ} (hp : proj N G = G) {a : ℝ}
    (ha : a = if edge then jetC ω G N else jetB ω G N) (ha0 : 0 < a)
    (he : dropped edge ω G N (retainSlope P edge) ≤ a / 2) :
    SparseSlope (slopeCount P + s) (slopeDegree P edge)
      (normalizeSlope (2 * π * a) (clipSlope (retainSlope P edge) (modelSlope edge ω G))) :=
  clipped_sparse edge ω hp (fun _ h => h.1) (retain_sparse hg edge) ha ha0 he

end KAM.Supplement
