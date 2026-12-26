import KAM.II.LiftDerivative

/-! Parallel bounds for two columns, with an absolute difference budget. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)


variable {ρ ρ' M N V W ω τ γ C r σ J : ℝ} {x y a b : Strip.Seq}

structure Pair (ρ M N : ℝ) (x y : Strip.Seq) : Prop where
  left : Mem ρ x
  right : Mem ρ y
  fst : size ρ x ≤ M
  snd : size ρ y ≤ M
  gap : size ρ (x-y) ≤ N

namespace Pair

theorem mono (h : Pair ρ M N x y) (hM : M ≤ V) (hN : N ≤ W) : Pair ρ V W x y :=
  ⟨h.left,h.right,h.fst.trans hM,h.snd.trans hM,h.gap.trans hN⟩

theorem restrict (h : Pair ρ M N x y) (hr : ρ' ≤ ρ) : Pair ρ' M N x y :=
  ⟨(h.left.restrict hr).1,(h.right.restrict hr).1,(h.left.restrict hr).2.trans h.fst,
   (h.right.restrict hr).2.trans h.snd,((h.left.sub h.right).1.restrict hr).2.trans h.gap⟩

theorem fst_nn (h : Pair ρ M N x y) : 0 ≤ M := (size_nonneg _ _).trans h.fst
theorem gap_nn (h : Pair ρ M N x y) : 0 ≤ N := (size_nonneg _ _).trans h.gap

theorem add (h : Pair ρ M N x y) (k : Pair ρ V W a b) : Pair ρ (M+V) (N+W) (x+a) (y+b) := by
  obtain ⟨hl,hl'⟩ := h.left.add k.left
  obtain ⟨hr,hr'⟩ := h.right.add k.right
  refine ⟨hl,hr,hl'.trans (add_le_add h.fst k.fst),hr'.trans (add_le_add h.snd k.snd),?_⟩
  rw [show x+a-(y+b) = (x-y)+(a-b) by abel]
  exact ((h.left.sub h.right).1.add (k.left.sub k.right).1).2.trans (add_le_add h.gap k.gap)

theorem product (h : Pair ρ M N x y) (k : Pair ρ V W a b) (hp : 0 ≤ ρ) :
    Pair ρ (M*V) (N*V+W*M) (conv x a) (conv y b) := by
  obtain ⟨hl,hl'⟩ := h.left.product k.left hp
  obtain ⟨hr,hr'⟩ := h.right.product k.right hp
  refine ⟨hl,hr,hl'.trans (mul_le_mul h.fst k.fst (size_nonneg _ _) h.fst_nn),
    hr'.trans (mul_le_mul h.snd k.snd (size_nonneg _ _) h.fst_nn),?_⟩
  rw [show conv x a - conv y b = conv (x-y) a + conv (a-b) y by
    rw [h.left.sub_conv h.right k.left hp,k.left.sub_conv k.right h.right hp,
      conv_comm a,conv_comm b,sub_add_sub_cancel]]
  obtain ⟨hl,hl'⟩ := (h.left.sub h.right).1.product k.left hp
  obtain ⟨hr,hr'⟩ := (k.left.sub k.right).1.product h.right hp
  exact (hl.add hr).2.trans (add_le_add
    (hl'.trans (mul_le_mul h.gap k.fst (size_nonneg _ _) h.gap_nn))
    (hr'.trans (mul_le_mul k.gap h.snd (size_nonneg _ _) k.gap_nn)))

theorem scale (h : Pair ρ M N x y) {p q : ℂ} (hp : ‖p‖ ≤ V) (hq : ‖q‖ ≤ V)
    (hd : ‖p-q‖ ≤ W) : Pair ρ (V*M) (W*M+V*N) (p • x) (q • y) := by
  have hv := (norm_nonneg _).trans hp
  have hw := (norm_nonneg _).trans hd
  obtain ⟨hl,hl'⟩ := h.left.scale p
  obtain ⟨hr,hr'⟩ := h.right.scale q
  refine ⟨hl,hr,hl'.trans_le (mul_le_mul hp h.fst (size_nonneg _ _) hv),
    hr'.trans_le (mul_le_mul hq h.snd (size_nonneg _ _) hv),?_⟩
  rw [show p • x - q • y = (p-q) • x + q • (x-y) by
    rw [sub_smul,smul_sub,sub_add_sub_cancel]]
  obtain ⟨hl,hl'⟩ := h.left.scale (p-q)
  obtain ⟨hr,hr'⟩ := (h.left.sub h.right).1.scale q
  exact (hl.add hr).2.trans (add_le_add
    (hl'.trans_le (mul_le_mul hd h.fst (size_nonneg _ _) hw))
    (hr'.trans_le (mul_le_mul hq h.gap (size_nonneg _ _) hv)))

theorem mean (h : Pair ρ M N x y) :
    ‖x 0‖ ≤ M ∧ ‖y 0‖ ≤ M ∧ ‖x 0 - y 0‖ ≤ N :=
  ⟨h.left.mean_bound.trans h.fst,h.right.mean_bound.trans h.snd,
    (h.left.sub h.right).1.mean_bound.trans h.gap⟩

theorem inverse_mean (h : Pair ρ 2 N x y) (hl : 1/2 ≤ ‖x 0‖) (hr : 1/2 ≤ ‖y 0‖) :
    Pair ρ (2*2) (4*N*2+2*N) ((x 0)⁻¹ • x) ((y 0)⁻¹ • y) := by
  have hx : x 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy : y 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hp : ‖(x 0)⁻¹‖ ≤ 2 := by
    rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hx)]
    linarith
  have hq : ‖(y 0)⁻¹‖ ≤ 2 := by
    rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hy)]
    linarith
  apply h.scale hp hq
  rw [show (x 0)⁻¹ - (y 0)⁻¹ = (x 0)⁻¹ * (y 0)⁻¹ * (y 0 - x 0) by field_simp,
    norm_mul,norm_mul,norm_sub_rev]
  exact mul_le_mul ((mul_le_mul hp hq (norm_nonneg _) (by norm_num)).trans (by norm_num))
    h.mean.2.2 (norm_nonneg _) (by norm_num)

theorem neg_mean_scale (h : Pair ρ M N x y) (k : Pair ρ V W a b) :
    Pair ρ (M*V) (N*V+M*W) ((-x 0) • a) ((-y 0) • b) := by
  obtain ⟨hl,hr,hd⟩ := h.mean
  exact k.scale (by rwa [norm_neg]) (by rwa [norm_neg]) (by rwa [neg_sub_neg,norm_sub_rev])

theorem adjust (h : Pair ρ 2 N x y) (k : Pair ρ V W a b) (hp : 0 ≤ ρ)
    (hl : 1/2 ≤ ‖x 0‖) (hr : 1/2 ≤ ‖y 0‖) :
    Pair ρ (10*V) (25*N*V+10*W) (adjusted x a) (adjusted y b) := by
  have u := h.product k hp
  have v := u.add (u.neg_mean_scale (h.inverse_mean hl hr))
  unfold adjusted
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_smul,mul_smul]
  exact v.mono (by apply le_of_eq; ring) (by apply le_of_eq; ring)

theorem center (h : Pair ρ 2 N x y) (k : Pair ρ V W a b) (hp : 0 ≤ ρ) :
    Pair ρ (6*V) (5*N*V+6*W) (centeredProduct x a) (centeredProduct y b) := by
  have u := h.product k hp
  have v := u.add (u.neg_mean_scale h)
  unfold centeredProduct
  rw [sub_eq_add_neg,sub_eq_add_neg,← neg_smul,← neg_smul]
  exact v.mono (by apply le_of_eq; ring) (by apply le_of_eq; ring)

end Pair
end KAM.II
