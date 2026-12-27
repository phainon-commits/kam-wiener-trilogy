import KAM.Supplement.LargeModel

/-! Truncation at a prescribed set of positive indices and its exact discarded mass. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {G : X} {N : ℕ}

lemma clip_mem (edge : Bool) (ω : ℝ) (hp : proj N G = G) (A : ℕ → Prop) :
    Mem 0 (clipSlope A (modelSlope edge ω G)) := by
  refine mem_from_cut (N := N) ?_
  intro i hi
  simp [clipSlope,model_cut edge ω hp i hi]

lemma clip_drop (edge : Bool) (ω : ℝ) (hp : proj N G = G) (A : ℕ → Prop) :
    size 0 (modelSlope edge ω G - clipSlope A (modelSlope edge ω G)) =
      2 * π * dropped edge ω G N A := by
  have hd := model_real edge ω G
  have h := hd.minus (clip_real A hd)
  have hz : (modelSlope edge ω G - clipSlope A (modelSlope edge ω G)) 0 = 0 := by
    simp [clipSlope,model_zero]
  have hc (i : ℤ) (hi : N < i.natAbs) :
      (modelSlope edge ω G - clipSlope A (modelSlope edge ω G)) i = 0 := by
    simp [clipSlope,model_cut edge ω hp i hi]
  simp only [size,mass,weight,mul_zero,zero_mul,Real.exp_zero,one_mul]
  rw [symmetric_norm h hz hc, dropped,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.sub_apply,clipSlope,Int.natAbs_natCast]
  split
  · rw [sub_self,norm_zero,mul_zero,mul_zero]
  · rw [sub_zero,model_pair]

lemma clip_mass (edge : Bool) (ω : ℝ) (hp : proj N G = G) (A : ℕ → Prop) :
    (∑' i, ‖clipSlope A (modelSlope edge ω G) i‖) + 2 * π * dropped edge ω G N A =
      2 * π * (if edge then jetC ω G N else jetB ω G N) := by
  have h₁ := clip_mem edge ω hp A
  have h₂ := ((mem_from_cut (model_cut edge ω hp)).sub h₁).1
  rw [← model_mass edge ω hp, ← clip_drop edge ω hp]
  simp only [size,mass,weight,mul_zero,zero_mul,Real.exp_zero,one_mul]
  rw [← (h₁.abs_summable le_rfl).tsum_add (h₂.abs_summable le_rfl)]
  apply tsum_congr
  intro i
  simp only [Pi.sub_apply,clipSlope]
  split <;> simp

lemma clipped_error (edge : Bool) (ω : ℝ) (hp : proj N G = G) (A : ℕ → Prop)
    {u : Strip.Seq} (h : Mem 0 (D u - modelSlope edge ω G)) (x : ℝ) :
    ‖eval (D u) x - eval (clipSlope A (modelSlope edge ω G)) x‖ ≤
      size 0 (D u - modelSlope edge ω G) + 2 * π * dropped edge ω G N A := by
  have hv := mem_from_cut (model_cut edge ω hp)
  have hu := (h.add hv).1
  rw [sub_add_cancel] at hu
  have hc := clip_mem edge ω hp A
  have hz : |(x:ℂ).im| ≤ 0 := by simp
  refine (norm_sub_le_norm_sub_add_norm_sub _ (eval (modelSlope edge ω G) x) _).trans ?_
  rw [← hu.eval_sub hv hz, ← hv.eval_sub hc hz, ← clip_drop edge ω hp]
  exact add_le_add (h.eval_bound hz) ((hv.sub hc).1.eval_bound hz)

theorem clipped_sparse (edge : Bool) (ω : ℝ) (hp : proj N G = G)
    {A : ℕ → Prop} {m H : ℕ} (hdeg : ∀ q, A q → q ≤ H)
    (hs : ∃ S : Finset ℕ, S.card ≤ m ∧
      ∀ q : ℕ, 0 < q → A q → G.val (q:ℤ) ≠ 0 → q ∈ S)
    {a : ℝ} (ha : a = if edge then jetC ω G N else jetB ω G N) (ha0 : 0 < a)
    (he : dropped edge ω G N A ≤ a / 2) :
    SparseSlope m H (normalizeSlope (2 * π * a) (clipSlope A (modelSlope edge ω G))) := by
  have hmass := clip_mass edge ω hp A
  rw [← ha] at hmass
  have ht := clip_drop edge ω hp A
  have hn : 0 ≤ 2 * π * dropped edge ω G N A := by
    rw [← ht]
    exact tsum_nonneg (mass_nonneg _ _)
  apply normalized_sparse (by positivity) (clip_real A (model_real edge ω G))
  · simp [clipSlope,model_zero]
  · intro i hi
    exact if_neg (fun h => hi.not_ge (hdeg _ h))
  · obtain ⟨S,h₁,h₂⟩ := hs
    refine ⟨S,h₁,fun q hq he' => h₂ q hq ?_ ?_⟩
    · by_contra hq'
      exact he' (by simp [clipSlope,hq'])
    · intro eq
      exact he' (by simp [clipSlope,model_support edge ω eq])
  · linarith only [hmass,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * π)]
  · linarith only [hmass,hn]

end KAM.Supplement
