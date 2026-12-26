import KAM.I.FitSection

/-! From analytic shell disks and the formal finite-frequency polynomial
to actual low and high increments with the right radius factors. -/
open Filter Topology Metric
namespace KAM.I.Fit
open Grid
open Wiener (X L1)
open Strip (K phi)

variable {m d : ℕ} {ω r s c C t R : ℝ} {B H : X → ℕ → ℝ}
variable {P : ℕ → X → X} {F : X → X}

theorem DiskData.row (h : DiskData ω r s c t B H F) (hω : Irrational ω)
    (hs : 0 ≤ s) (hc : 0 < c) (ht : 0 < t) (p : Section m ω r s P)
    (x : X) (hx : ‖x‖ ≤ 1) (i : ℕ) :
    ∃ a : ℕ → X, (∀ j, ‖a j‖ ≤ B x i) ∧
      inc (fun n => P n (t • x)) i = t • Grid.row m a (t*size i/(2*c)) ∧
      (t*size i ≤ c → Tendsto (fun n => t • Grid.row n a (t*size i/(2*c))) atTop
        (𝓝 (inc (fun n => F (t • pref n x)) i))) := by
  obtain ⟨U,V,hU,hV,hu,hv,hb⟩ := h.disk x hx i
  let R := 2*c / (size i:ℝ)
  let z := t * size i / (2*c)
  have hi := size_pos i
  have hR : 0 < R := by unfold R; positivity
  have hz : 0 < z := by unfold z; positivity
  have hrz : R*z = t := by unfold R z; field_simp
  have htr : t*R⁻¹ = z := by rw [← hrz]; field_simp
  have hh := normalized hR hU hV hb (fun w hw hw' => by
    rw [hu w hw hw',hv w hw hw']
    exact ⟨Subtype.property _,Subtype.property _⟩)
  refine ⟨hh.co,hh.co_bound,hh.partial ?_,?_⟩
  · have hu' := p.on_disk hω hs (i+1) x hU z
    have hv' := p.on_disk hω hs i x hV z
    rw [hrz] at hu' hv'
    change (P (i+1) (t • x)).val - (P i (t • x)).val =
      t • Grid.row m (fun j => diskCoeff (deltaCurve R U V) (j+1)) z
    simp_rw [delta_shift hR hU hV hh]
    rw [hu',hv',← smul_sub,row_linear,smul_smul,htr]
  · intro hl
    have hz' : z ≤ 1/2 := by unfold z; rw [div_le_iff₀ (by positivity)];linarith
    apply hh.convergence hz hz'
    change t • deltaCurve R U V z = z • ((F (t • pref (i+1) x)).val - (F (t • pref i x)).val)
    rw [deltaCurve,smul_smul,htr,hu z hz hz',hv z hz hz',hrz]

theorem shell_of_disk (hω : Irrational ω) (hs : 0 ≤ s) (hc : 0 < c) (ht : 0 < t)
    (h : DiskData ω r s c t (fun x i => C*mass x i*phi ω (r-s) (size i))
      (fun x i => C*mass x i*phi ω (r-s) (min (size i : ℝ) (1/t))) F)
    (p : Section m ω r s P) (hp : ∀ n, DegreeLE m (P n)) :
    ShellData m ω (r-s) t c C F P := by
  refine ⟨hp,fun x => (p.vanish x).trans h.zero.symm,h.limit,h.high,?_⟩
  intro x hx i hl
  obtain ⟨a,ha,he,hh⟩ := h.row hω hs hc ht p x hx i
  exact ⟨a,ha,hh hl,he⟩

theorem ray_of_disk (hω : Irrational ω) (hs : 0 ≤ s) (hc : 0 < c) (ht : 0 < t)
    (h : DiskData ω r s c t (fun x i => C*mass x i/(size i:ℝ)^d)
      (fun x i => C*mass x i/(size i:ℝ)^d) F)
    {T : X → X} (p : Section (d+1) ω r s (fun i x => T (pref i x))) :
    RayShell d t c C F T := by
  have hz := p.vanish 0
  rw [map_zero] at hz
  refine ⟨h.zero.trans hz.symm,h.limit,?_⟩
  intro x hx i
  obtain ⟨a,ha,he,hh⟩ := h.row hω hs hc ht p x hx i
  simp only [map_smul] at he
  exact ⟨a,ha,he,hh,h.high x hx i⟩

end KAM.I.Fit
