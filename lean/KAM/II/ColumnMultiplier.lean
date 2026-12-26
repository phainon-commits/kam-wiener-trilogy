import KAM.II.ColumnInverse

/-! Control of differences of Jacobi reciprocals by differences of slopes. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)


variable {ρ ρ' M N V W ω τ γ C r σ J : ℝ} {x y a b : Strip.Seq}

theorem Pair.reciprocal (h : Pair ρ M N x y) (hp : 0 ≤ ρ)
    (ha : Mem ρ a) (hb : Mem ρ b) (ha' : size ρ a ≤ 2) (hb' : size ρ b ≤ 2)
    (hx : conv x a = unit) (hy : conv y b = unit) :
    Pair ρ 2 (4*N) a b := by
  refine ⟨ha,hb,ha',hb',?_⟩
  have he : conv (x-y) (conv a b) = b-a := by
    rw [h.left.sub_conv h.right (ha.product hb hp).1 hp,
      ← conv_assoc (weight_pos ρ) (weight_add hp) h.left.summable ha.summable hb.summable,
      hx,conv_comm a,← conv_assoc (weight_pos ρ) (weight_add hp) h.right.summable
        hb.summable ha.summable,hy]
    simp [unit]
  have hv := ha.product hb hp
  have hz : size ρ (conv a b) ≤ 4 :=
    hv.2.trans ((mul_le_mul ha' hb' (size_nonneg _ _) (by norm_num)).trans (by norm_num))
  have hq := ((h.left.sub h.right).1.product hv.1 hp).2.trans
    (mul_le_mul h.gap hz (size_nonneg _ _) h.gap_nn)
  rwa [he,← size_neg ρ (b-a),neg_sub,mul_comm N] at hq

theorem Pair.jacobi {u v : Strip.Seq} (h : Pair ρ 2 N (Newton.slope u) (Newton.slope v))
    (ω : ℝ) (hp : 0 ≤ ρ) :
    Pair ρ 4 (4*N) (Newton.jacobi ω u) (Newton.jacobi ω v) := by
  let p := Newton.slope u
  let q := Newton.slope v
  have ht : Pair ρ 2 N (translate ω p) (translate ω q) := by
    obtain ⟨hl,hl'⟩ := h.left.translate_bound ω
    obtain ⟨hr,hr'⟩ := h.right.translate_bound ω
    refine ⟨hl,hr,hl'.trans_le h.fst,hr'.trans_le h.snd,?_⟩
    rw [show translate ω p - translate ω q = translate ω (p-q) by
      funext i; simp [translate,mul_sub]]
    exact ((h.left.sub h.right).1.translate_bound ω).2.trans_le h.gap
  exact (h.product ht hp).mono (by norm_num) (by linarith)

theorem slope_pair {u v : Strip.Seq} (hu : Mem ρ (D u)) (hv : Mem ρ (D v))
    (h₁ : size ρ (D u) ≤ 1/16) (h₂ : size ρ (D v) ≤ 1/16)
    (h : size ρ (D (u-v)) ≤ N) : Pair ρ 2 N (Newton.slope u) (Newton.slope v) := by
  refine ⟨mem_slope hu,mem_slope hv,slope_size hu h₁,slope_size hv h₂,?_⟩
  rw [Newton.slope,Newton.slope,add_sub_add_left_eq_sub,
    show D u - D v = D (u-v) by funext i; simp [D,mul_sub]]
  exact h

end KAM.II
