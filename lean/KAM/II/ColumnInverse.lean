import KAM.II.ColumnPair

/-! The two cohomological losses. Only supremum bounds are needed on
the initial source, including for the difference of the sources. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)


variable {ρ ρ' M N V W ω τ γ C r σ J : ℝ} {x y a b : Strip.Seq}

structure SupPair (ρ M N : ℝ) (x y : Strip.Seq) : Prop where
  left : Mem ρ x
  right : Mem ρ y
  fst : SupBound ρ M x
  snd : SupBound ρ M y
  gap : SupBound ρ N (x-y)

theorem Pair.toSup (h : Pair ρ M N x y) : SupPair ρ M N x y :=
  ⟨h.left,h.right,fun _ hz => (h.left.eval_bound hz.le).trans h.fst,
   fun _ hz => (h.right.eval_bound hz.le).trans h.snd,
   fun _ hz => ((h.left.sub h.right).1.eval_bound hz.le).trans h.gap⟩

theorem SupPair.nonneg (h : SupPair ρ M N x y) (hp : 0 < ρ) : 0 ≤ M ∧ 0 ≤ N :=
  ⟨(norm_nonneg _).trans (h.fst 0 (by simpa using hp)),
   (norm_nonneg _).trans (h.gap 0 (by simpa using hp))⟩

theorem SupPair.product (h : SupPair ρ M N x y) (k : SupPair ρ V W a b) (hp : 0 < ρ) :
    SupPair ρ (M*V) (N*V+W*M) (conv x a) (conv y b) := by
  obtain ⟨hm,hn⟩ := h.nonneg hp
  obtain ⟨_,hw⟩ := k.nonneg hp
  have hl := (h.left.product k.left hp.le).1
  have hr := (h.right.product k.right hp.le).1
  refine ⟨hl,hr,?_,?_,?_⟩
  · intro z hz
    rw [h.left.eval_conv k.left hz.le,norm_mul]
    exact mul_le_mul (h.fst z hz) (k.fst z hz) (norm_nonneg _) hm
  · intro z hz
    rw [h.right.eval_conv k.right hz.le,norm_mul]
    exact mul_le_mul (h.snd z hz) (k.snd z hz) (norm_nonneg _) hm
  · intro z hz
    rw [hl.eval_sub hr hz.le,h.left.eval_conv k.left hz.le,h.right.eval_conv k.right hz.le,
      show eval x z * eval a z - eval y z * eval b z =
        eval (x-y) z * eval a z + eval (a-b) z * eval y z by
          rw [h.left.eval_sub h.right hz.le,k.left.eval_sub k.right hz.le]; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (h.gap z hz) (k.fst z hz) (norm_nonneg _) hn)
      (mul_le_mul (k.gap z hz) (h.snd z hz) (norm_nonneg _) hw)

theorem SupPair.inverse (h : SupPair ρ M N x y) (hd : dioph ω τ γ)
    (ht : 0 ≤ τ) (hg : 0 < γ) (hs : 0 < σ) (hr : σ < ρ) (hw : ρ ≤ 1)
    (hc : SingleCost ω σ J) :
    Pair (ρ-σ) (J*M) (J*N) (solvePlus ω x) (solvePlus ω y) ∧
    Pair (ρ-σ) (J*M) (J*N) (solveMinus ω x) (solveMinus ω y) := by
  have h₁ := hc hr hw h.left h.fst
  have h₂ := hc hr hw h.right h.snd
  have h₃ := hc hr hw (h.left.sub h.right).1 h.gap
  simp only [solveMinus,solvePlus,map_sub,neg_sub] at h₃
  exact ⟨⟨(h.left.solve_plus hs ht hg hd).1,(h.right.solve_plus hs ht hg hd).1,
    h₁.1,h₂.1,h₃.1⟩,⟨(h.left.solve_minus hs ht hg hd).1,(h.right.solve_minus hs ht hg hd).1,
    h₁.2,h₂.2,by simpa only [solveMinus,solvePlus,neg_sub_neg] using h₃.2⟩⟩

theorem response_pair {u v : Strip.Seq} (hslope : Pair ρ 2 N (Newton.slope u) (Newton.slope v))
    (hb : Pair ρ 2 W a b) (ha₀ : 1/2 ≤ ‖a 0‖) (hb₀ : 1/2 ≤ ‖b 0‖)
    (h : SupPair ρ M V x y) (hd : dioph ω τ γ) (ht : 0 ≤ τ) (hg : 0 < γ)
    (hs : 0 < σ) (hr : 2*σ < ρ) (hw : ρ ≤ 1) (hc : SingleCost ω σ J) :
    Pair (ρ-σ-σ) (120*J^2*M) (J^2 * (160*N*M + 300*W*M + 120*V))
      (JacobiResponse ω u a x) (JacobiResponse ω v b y) := by
  have ht₁ := hslope.toSup.product h (by linarith)
  have ht₂ := (ht₁.inverse hd ht hg hs (by linarith) hw hc).2
  have ht₃ := (hb.restrict (show ρ-σ ≤ ρ by linarith)).adjust ht₂ (by linarith) ha₀ hb₀
  have ht₄ := (ht₃.toSup.inverse hd ht hg hs (by linarith) (by linarith) hc).1
  have ht₅ := (hslope.restrict (show ρ-σ-σ ≤ ρ by linarith)).center ht₄ (by linarith)
  exact ht₅.mono (by apply le_of_eq; ring) (by apply le_of_eq; ring)

end KAM.II
