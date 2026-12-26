import KAM.I.GridBoxLine

/-! Explicit low and high amplitudes in the weighted real chart. -/
noncomputable section
namespace KAM.I.Shell
open Newton Strip
open Wiener (X L1)
variable {ω τ γ C r s A ν : ℝ} {a b : X} {q p : ℕ}

def LowCosine (r : ℝ) (a : X) := ∀ k : ℤ, Jet.unpack r a k =
  if k = 1 ∨ k = -1 then ((1/2:ℝ):ℂ) else 0

def HighCosine (r : ℝ) (p q : ℕ) (b : X) := ∀ k : ℤ, Jet.unpack r b k =
  if k = (p:ℤ) ∨ k = -(p:ℤ) then (((q:ℝ)^(-r)/2:ℝ):ℂ) else 0

theorem low_exists (hr : 0 ≤ r) : ∃ a : X, ‖a‖ ≤ 1 ∧ LowCosine r a := by
  obtain ⟨a,ha,he⟩ := Jet.cosine hr (p := 1) (q := 1) one_pos le_rfl
  exact ⟨a,ha,fun k => by simpa using he k⟩

theorem low_cut (h : LowCosine r a) : cut 1 (Jet.unpack r a) = Jet.unpack r a := by
  funext k
  rw [cut,h]
  by_cases hk : k=1 ∨ k= -1
  · rcases hk with rfl|rfl <;> norm_num [level]
  · simp [hk]

theorem high_band (hb : ‖b‖ ≤ 1) (he : HighCosine r p q b)
    (hp : p ≤ q) (hq : q ≤ 2*p) : Band r q 1 (Jet.unpack r b) := by
  have hm (i : ℤ) (hi : Jet.unpack r b i ≠ 0) : i = (p:ℤ) ∨ i = -(p:ℤ) := by
    by_contra hh
    exact hi (by rw [he,if_neg hh])
  refine ⟨?_,(from_unit r b hb).size_le,?_⟩
  · apply finite_force (s := Wiener.indices p)
    · intro i hi
      by_contra hne
      rw [Wiener.mem_indices] at hi
      have hh := hm i hne
      omega
    · exact (Jet.unpack_real _ _).1
  · intro i hi
    have hh : (q:ℝ) ≤ 2*p := by exact_mod_cast hq
    have hp' : (p:ℝ) ≤ q := by exact_mod_cast hp
    rcases hm i hi with rfl|rfl <;> simp <;> constructor <;> linarith

theorem cosines (ha : LowCosine r a) (hb : HighCosine r p q b) (hp : 1 < p)
    (x y t : ℝ) :
    Jet.unpack r (x • a + (t*y) • b) = Jet.pair p (x/2) (y*((q:ℝ)^(-r)/2)) t := by
  rw [map_add,real_scalar,real_scalar]
  funext i
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,ha,hb,Jet.pair]
  by_cases h : i=1 ∨ i= -1
  · rw [if_pos h,if_neg (by omega),if_pos h]
    push_cast
    ring
  · rw [if_neg h,if_neg h]
    split <;> push_cast <;> ring

end KAM.I.Shell
