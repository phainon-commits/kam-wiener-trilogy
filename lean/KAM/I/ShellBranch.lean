import KAM.I.ShellBands

/-! A single branch on the union of the real interval and the shrinking disks. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton
open scoped ComplexConjugate

def Allowed (τ C r : ℝ) (n : ℕ) (z : ℂ) : Prop :=
  (conj z = z ∧ ‖z‖ ≤ small τ C r) ∨ ‖z‖ ≤ small τ C r / level n

def loadBand (n : ℕ) (f : Strip.Seq) (z θ : ℂ) :=
  z • cut n f + (z*θ) • band n f

def Good (ω τ C r : ℝ) (n : ℕ) (f u v : Strip.Seq) (z θ : ℂ) : Prop :=
  Prefix ω τ C r (level n) ‖z‖ (spent r (n+1) f) (loadBand n f z θ) v ∧
    Restart ω τ C r (level n) ‖z‖ (charge r n f) (loadBand n f z θ) u v

open Classical in
def extend (ω τ C r : ℝ) (n : ℕ) (f u : Strip.Seq) (z θ : ℂ) : Strip.Seq :=
  if h : ∃ v, Good ω τ C r n f u v z θ then h.choose else 0

def branch (ω τ C r : ℝ) (f : Strip.Seq) (z : ℂ) : ℕ → Strip.Seq :=
  Nat.rec (motive := fun _ => Strip.Seq) 0 (fun n u => extend ω τ C r n f u z 1)

variable {ω τ γ C r : ℝ} {f u : Strip.Seq} {n : ℕ} {z θ : ℂ}

theorem Allowed.le (hz : Allowed τ C r n z) (hc : 0 < C) :
    ‖z‖ ≤ small τ C r :=
  hz.elim And.right (fun h => h.trans
    (div_le_self (small_pos τ hc r).le (level_ge n)))

theorem Allowed.prev (hz : Allowed τ C r (n+1) z) (hc : 0 < C) : Allowed τ C r n z := by
  apply hz.imp_right
  intro h
  apply h.trans
  apply div_le_div_of_nonneg_left (small_pos τ hc r).le (level_pos n)
  linarith [level_succ n, level_pos n]

@[simp] theorem load_one (n : ℕ) (f : Strip.Seq) (z : ℂ) :
    loadBand n f z 1 = z • cut (n+1) f := by
  rw [loadBand,mul_one,band,smul_sub,add_sub_cancel]

theorem Regime.extension (h : Regime ω τ γ C r) (d : Data r f) (hz : Allowed τ C r n z)
    (hθ : ‖θ‖ ≤ 2)
    (hu : Prefix ω τ C r (level n / 2) ‖z‖ (spent r n f) (z • cut n f) u)
    (hre : conj z = z → RealSeq u) :
    Good ω τ C r n f u (extend ω τ C r n f u z θ) z θ := by
  have hc : ‖z*θ‖ ≤ 2*‖z‖ := by
    rw [norm_mul,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hθ (norm_nonneg _)
  have hm : spent r n f + charge r n f ≤ 1 := (d.split n).trans_le (d.cut_mem _).2
  have hh := h.add_band (level_ge n) (norm_nonneg z) (hz.le h.positive)
    (charge_nonneg r n f) (spent_nonneg r n f) hm hc hu (d.band_bound n)
    (d.band_mem n) (hz.imp_left (fun hz' => hre hz'.1))
  rw [d.split n] at hh
  have he : ∃ v, Good ω τ C r n f u v z θ := hh
  rw [extend,dif_pos he]
  exact he.choose_spec

theorem start (ω τ C r : ℝ) (d : Data r f) (z : ℂ) :
    Prefix ω τ C r (level 0 / 2) ‖z‖ (spent r 0 f) (z • cut 0 f) 0 := by
  have hd : D 0 = 0 := map_zero (Coeff.diagonal mode)
  have hs : spent r 0 f = 0 := by simp [spent,d.cut_zero,Wiener.size]
  rw [d.cut_zero,smul_zero,hs]
  constructor
  · exact ⟨mem_zero,rfl⟩
  · refine ⟨rfl,mem_zero _,?_,?_,?_⟩
    · rw [hd]; exact mem_zero _
    · rw [hd,size_zero]; norm_num
    · intro x _
      simp [Flux.defect,Newton.lift,eval]
      ring
  · rw [hd,size_zero,mul_zero]

theorem Good.setup {v : Strip.Seq} (h : Regime ω τ γ C r) (d : Data r f)
    (hz : Allowed τ C r n z) (hg : Good ω τ C r n f u v z θ) :
    Setup ω τ γ C (radius (level n)) (delta (level n))
      (err r (level n) ‖z‖ (charge r n f)) (loadBand n f z θ) := by
  have ht := (d.split n).trans_le (d.cut_mem _).2
  exact h.setup (level_ge n) (norm_nonneg z) (hz.le h.positive) (charge_nonneg _ _ _)
    (by linarith [spent_nonneg r n f]) hg.1.force

theorem Regime.at_level (h : Regime ω τ γ C r) (d : Data r f) (hz : Allowed τ C r n z) :
    Prefix ω τ C r (level n / 2) ‖z‖ (spent r n f) (z • cut n f) (branch ω τ C r f z n) ∧
      (conj z = z → RealSeq (branch ω τ C r f z n)) := by
  induction n with
  | zero => exact ⟨start ω τ C r d z,fun _ i => by simp [branch]⟩
  | succ n ih =>
    have hn := hz.prev h.positive
    obtain ⟨hu,hr⟩ := ih hn
    have ha := h.extension d hn (θ := 1) (by simp) hu hr
    constructor
    · rw [level_succ,← load_one n f z]
      exact ha.1
    · intro hx
      have hb : RealSeq (loadBand n f z 1) := by
        rw [load_one]
        intro k
        simp [d.cut_real (n+1) k,hx]
      exact ha.2.produced.real (Good.setup h d hn ha) hb (hr hx)

theorem Regime.last (h : Regime ω τ γ C r) (d : Data r f) (hz : Allowed τ C r n z)
    (hθ : ‖θ‖ ≤ 2) :
    Good ω τ C r n f (branch ω τ C r f z n)
      (extend ω τ C r n f (branch ω τ C r f z n) z θ) z θ :=
  h.extension d hz hθ (h.at_level d hz).1 (h.at_level d hz).2

end KAM.I.Shell
