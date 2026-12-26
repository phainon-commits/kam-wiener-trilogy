import KAM.III.FlowTaylor
import KAM.III.Relative

/-! Wiener estimates used on the same analytic strip. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

variable {ρ : ℝ} {f g u v : Strip.Seq}

theorem size_diff_prod (hp : 0 ≤ ρ) (hf : Mem ρ f) (hg : Mem ρ g) (hu : Mem ρ u) (hv : Mem ρ v) :
    size ρ (conv f g - conv u v) ≤ size ρ (f-u) * size ρ g + size ρ u * size ρ (g-v) := by
  have ha := ((hf.sub hu).1.product hg hp)
  have hb := hu.product (hg.sub hv).1 hp
  have he : conv f g - conv u v = conv (f-u) g + conv u (g-v) := by
    apply ((hf.product hg hp).1.sub (hu.product hv hp).1).1.eval_ext (ha.1.add hb.1).1 hp hp
    intro x
    have hx : |(x:ℂ).im| ≤ ρ := by simpa using hp
    rw [(hf.product hg hp).1.eval_sub (hu.product hv hp).1 hx,ha.1.eval_add hb.1 hx,
      hf.eval_conv hg hx,hu.eval_conv hv hx,(hf.sub hu).1.eval_conv hg hx,
      hu.eval_conv (hg.sub hv).1 hx,hf.eval_sub hu hx,hg.eval_sub hv hx]
    ring
  rw [he]
  exact (ha.1.add hb.1).2.trans (add_le_add ha.2 hb.2)

theorem diff_translate (ω : ℝ) (hf : Mem ρ f) (hg : Mem ρ g) :
    size ρ (translate ω f - translate ω g) = size ρ (f-g) := by
  have he : translate ω f - translate ω g = translate ω (f-g) := by
    ext i
    simp only [Pi.sub_apply, translate, mul_sub]
  rw [he]
  exact ((hf.sub hg).1.translate_bound ω).2

def edge (ω : ℝ) (ξ : Strip.Seq) := translate ω ξ - ξ
def slope (u ξ : Strip.Seq) := unit + compose (D u) ξ
def pair (ω : ℝ) (u ξ : Strip.Seq) := conv (slope u ξ) (translate ω (slope u ξ))
def current (ω : ℝ) (u ξ : Strip.Seq) := conv (pair ω u ξ) (edge ω ξ)
def source (ω : ℝ) (u ξ : Strip.Seq) := current ω u ξ - translate (-ω) (current ω u ξ)

theorem edge_mem (ω : ℝ) (hf : Mem ρ f) : Mem ρ (edge ω f) ∧ size ρ (edge ω f) ≤ 2*size ρ f := by
  obtain ⟨h,k⟩ := hf.translate_bound ω
  exact ⟨(h.sub hf).1,(h.sub hf).2.trans_eq (by rw [k,two_mul])⟩

theorem edge_linear (ω : ℝ) (f g : Strip.Seq) :
    edge ω f - edge ω g = edge ω (f-g) := by
  funext i
  simp only [Pi.sub_apply,edge,translate]
  ring

theorem edge_mean (ω : ℝ) (f : Strip.Seq) : edge ω f 0 = 0 := by
  simp [edge,translate,wave,mode]

theorem pair_dist (hp : 0 ≤ ρ) (ω : ℝ) (hf : Mem ρ f) (hg : Mem ρ g)
    (ha : size ρ f ≤ 2) (hb : size ρ g ≤ 2) :
    size ρ (conv f (translate ω f) - conv g (translate ω g)) ≤ 4*size ρ (f-g) := by
  have hh := size_diff_prod hp hf (hf.translate_bound ω).1 hg (hg.translate_bound ω).1
  rw [diff_translate ω hf hg,(hf.translate_bound ω).2] at hh
  have hk := size_nonneg ρ (f-g)
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left ha hk)
    (mul_le_mul_of_nonneg_right hb hk)).trans_eq (by ring))

theorem translate_unit (ω : ℝ) : translate ω unit = unit := by
  funext i
  by_cases he : i = 0
  · simp [he,translate,wave,mode]
  simp [translate,unit,spike,he]

theorem pair_small (hp : 0 ≤ ρ) (ω : ℝ) (hf : Mem ρ f) (hs : size ρ f ≤ 2)
    (hh : size ρ (f-unit) ≤ 1/16) :
    size ρ (conv f (translate ω f)-unit) ≤ 1/4 := by
  have hb := pair_dist hp ω hf (unit_mem ρ) hs (by norm_num)
  rw [translate_unit,show conv unit unit = unit by exact unit_conv _] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq (by norm_num))

end KAM.III.Flow
