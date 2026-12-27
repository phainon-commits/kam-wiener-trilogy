import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.Positivity
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Uniformity

noncomputable section
namespace KAM.Supplement

open Filter Set
open scoped Topology

private def varCode (z : ℤ) : ℝ := 1 / ((Encodable.encode z : ℝ) + 1)

private theorem varCode_pos (z : ℤ) : 0 < varCode z := by unfold varCode; positivity

private theorem varCode_le_one (z : ℤ) : varCode z ≤ 1 := by
  unfold varCode
  apply (div_le_one₀ (by positivity : 0 < (Encodable.encode z : ℝ) + 1)).2
  have h := Nat.cast_nonneg (α:=ℝ) (Encodable.encode z)
  linarith

private theorem varCode_inj : Function.Injective varCode := by
  intro a b h
  unfold varCode at h
  have ha : (Encodable.encode a : ℝ) + 1 ≠ 0 := by positivity
  have hb : (Encodable.encode b : ℝ) + 1 ≠ 0 := by positivity
  field_simp [ha,hb] at h
  apply Encodable.encode_injective
  exact_mod_cast (show (Encodable.encode a : ℝ) = (Encodable.encode b : ℝ) by linarith)

def varSettles (u : ℕ → ℤ) : Prop := ∃ a, ∀ᶠ n in atTop, u n = a

def varEscapes (u : ℕ → ℤ) : Prop := ∀ a, ∀ᶠ n in atTop, u n ≠ a

private theorem varCode_limit {u : ℕ → ℤ} {a : ℝ} (ha : 0 ≤ a)
    (h : Tendsto (fun n => varCode (u n)) atTop (𝓝 a)) :
    varSettles u ∨ varEscapes u := by
  classical
  by_cases hz : a = 0
  · right
    intro j
    have h' : a ≠ varCode j := by rw [hz]; exact (varCode_pos j).ne
    exact (h.eventually_ne h').mono (fun n hn hj => hn (congrArg varCode hj))
  · left
    have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    obtain ⟨N,hN⟩ := exists_nat_gt (2/a)
    let T : Finset ℝ := (Finset.range (N+1)).image
      (fun l : ℕ => (1:ℝ)/((l:ℝ)+1))
    have hT : ∀ᶠ n in atTop, varCode (u n) ∈ T := by
      filter_upwards [(tendsto_order.1 h).1 (a/2) (by linarith)] with n hn
      dsimp [T]
      apply Finset.mem_image.mpr
      refine ⟨Encodable.encode (u n), ?_, rfl⟩
      apply Finset.mem_range.mpr
      have hden : 0 < (Encodable.encode (u n) : ℝ)+1 := by positivity
      have he : (Encodable.encode (u n) : ℝ)+1 < 2/a := by
        have hb := (lt_div_iff₀ hden).mp (show a/2 < 1/((Encodable.encode (u n):ℝ)+1) from hn)
        apply (lt_div_iff₀ hap).mpr
        nlinarith only [hb]
      have he' : (Encodable.encode (u n) : ℝ) < (N : ℝ)+1 := by linarith
      exact_mod_cast he'
    let T' := T.erase a
    have hopen : IsOpen ((T' : Set ℝ)ᶜ) := T'.finite_toSet.isClosed.isOpen_compl
    have ha' : a ∈ ((T' : Set ℝ)ᶜ) := by simp [T']
    have huv : ∀ᶠ n in atTop, varCode (u n) = a := by
      filter_upwards [hT, h.eventually (hopen.mem_nhds ha')] with n hn hn'
      by_contra hne
      exact hn' (Finset.mem_erase.mpr ⟨hne,hn⟩)
    obtain ⟨n₀,hn₀⟩ := huv.exists
    exact ⟨u n₀,huv.mono fun n hn => varCode_inj (hn.trans hn₀.symm)⟩

theorem var_discrete_subseq {ι : Type*} [Countable ι] (u : ℕ → ι → ℤ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i,
      varSettles (fun n => u (φ n) i) ∨ varEscapes (fun n => u (φ n) i) := by
  let f : ℕ → ι → Icc (0:ℝ) 1 := fun n i =>
    ⟨varCode (u n i),varCode_pos _ |>.le,varCode_le_one _⟩
  let _ : CompactSpace (Icc (0:ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨a,φ,hφ,hf⟩ := CompactSpace.tendsto_subseq f
  refine ⟨φ,hφ,fun i => varCode_limit (a i).property.1 ?_⟩
  exact ((continuous_subtype_val.comp (continuous_apply i)).continuousAt.tendsto.comp hf)

def varDot {ι : Type*} [Fintype ι] (k u : ι → ℤ) : ℤ :=
  ∑ i, k i * u i

theorem varDot_add_left {ι : Type*} [Fintype ι] (a b u : ι → ℤ) :
    varDot (a+b) u = varDot a u + varDot b u := by
  simp [varDot, add_mul, Finset.sum_add_distrib]

theorem varDot_smul_left {ι : Type*} [Fintype ι] (a : ℤ) (k u : ι → ℤ) :
    varDot (a • k) u = a * varDot k u := by
  simp [varDot, Finset.mul_sum, mul_assoc]

def varStable {ι : Type*} [Fintype ι] (r : ℕ → ι → ℤ) : Submodule ℤ (ι → ℤ) where
  carrier := {k | varSettles (fun n => varDot k (r n))}
  zero_mem' := ⟨0, Eventually.of_forall fun n => by simp [varDot]⟩
  add_mem' := by
    intro k l hk hl
    obtain ⟨a,ha⟩ := hk
    obtain ⟨b,hb⟩ := hl
    exact ⟨a+b, (ha.and hb).mono fun n hn => by simp only [varDot_add_left, hn.1, hn.2]⟩
  smul_mem' := by
    intro a k hk
    obtain ⟨b,hb⟩ := hk
    exact ⟨a*b, hb.mono fun n hn => by simp only [varDot_smul_left, hn]⟩

def varEqualSub {ι : Type*} [Fintype ι] (u v : ι → ℤ) : Submodule ℤ (ι → ℤ) where
  carrier := {k | varDot k u = varDot k v}
  zero_mem' := by simp [varDot]
  add_mem' := by
    intro k l hk hl
    change varDot (k+l) u = varDot (k+l) v
    rw [varDot_add_left,varDot_add_left,hk,hl]
  smul_mem' := by
    intro a k hk
    change varDot (a • k) u = varDot (a • k) v
    rw [varDot_smul_left,varDot_smul_left,hk]

theorem var_stable_reference {ι : Type*} [Fintype ι] (r : ℕ → ι → ℤ) :
    ∃ n₀, ∀ᶠ n in atTop, ∀ k ∈ varStable r, varDot k (r n) = varDot k (r n₀) := by
  classical
  have hfg : (varStable r).FG := IsNoetherian.noetherian _
  obtain ⟨S,hSfin,hS⟩ := Submodule.fg_def.mp hfg
  have hev (k : ι → ℤ) : ∃ a, k ∈ S → ∀ᶠ n in atTop, varDot k (r n) = a := by
    by_cases h : k ∈ S
    · have hs : k ∈ varStable r := hS ▸ Submodule.subset_span h
      obtain ⟨a,ha⟩ := hs
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose a ha using hev
  have ht : ∀ᶠ n in atTop, ∀ k ∈ hSfin.toFinset, varDot k (r n) = a k :=
    (eventually_all_finset _).2 (fun k hk => ha k (hSfin.mem_toFinset.mp hk))
  obtain ⟨n₀,hn₀⟩ := ht.exists
  refine ⟨n₀, ht.mono fun n hn k hk => ?_⟩
  have hsub : Submodule.span ℤ S ≤ varEqualSub (r n) (r n₀) :=
    Submodule.span_le.mpr (fun l hl =>
      (hn l (hSfin.mem_toFinset.mpr hl)).trans (hn₀ l (hSfin.mem_toFinset.mpr hl)).symm)
  exact hsub (hS ▸ hk)

end KAM.Supplement
