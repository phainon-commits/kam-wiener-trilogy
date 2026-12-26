import KAM.II.PacketPhase
import KAM.I.NewtonReal
import KAM.II.TransferData
import Mathlib.Data.Int.ModEq

noncomputable section
namespace KAM.II.Packet
open I.Strip

def residueEquiv (M : ℕ) (hM : 0 < M) (b : ℤ) :
    ℤ ≃ {i : ℤ // i % (M:ℤ) = b % (M:ℤ)} := by
  let f : ℤ → {i : ℤ // i % (M:ℤ) = b % (M:ℤ)} := fun n =>
    ⟨b+(M:ℤ)*n, by
      have h : b ≡ b+(M:ℤ)*n [ZMOD (M:ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨n,by ring⟩
      exact h.symm⟩
  apply Equiv.ofBijective f
  constructor
  · intro n m he
    have h := congrArg Subtype.val he
    change b+(M:ℤ)*n=b+(M:ℤ)*m at h
    have hMn : (M:ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hMn (add_left_cancel h)
  · intro i
    have hi : b ≡ i.val [ZMOD (M:ℤ)] := i.property.symm
    obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.mp hi
    refine ⟨n, Subtype.ext ?_⟩
    change b+(M:ℤ)*n=i.val
    rw [← hn]
    ring

theorem tsum_residue (M : ℕ) (hM : 0 < M) (b : ℤ) (F : ℤ → ℝ) :
    (∑' i : ℤ, if i%(M:ℤ)=b%(M:ℤ) then F i else 0) =
      ∑' n : ℤ, F (b+(M:ℤ)*n) := by
  let s : Set ℤ := {i | i%(M:ℤ)=b%(M:ℤ)}
  have he (i : ℤ) : (if i%(M:ℤ)=b%(M:ℤ) then F i else 0) = s.indicator F i := by
    by_cases hi : i ∈ s
    · rw [Set.indicator_of_mem hi, if_pos (show i%(M:ℤ)=b%(M:ℤ) from hi)]
    · rw [Set.indicator_of_notMem hi, if_neg (show i%(M:ℤ)≠b%(M:ℤ) from hi)]
  simp_rw [he]
  rw [← tsum_subtype]
  exact ((residueEquiv M hM b).tsum_eq (fun i : s => F i.val)).symm

theorem residue_of_eval (ψ d dd : ℝ → ℝ) (K : ℝ) (M : ℕ) (hM : 0 < M)
    (hK : 0 ≤ K) (hp : ∀ x, HasDerivAt ψ (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdd : Continuous dd) (hcurv : ∀ x, |dd x| ≤ K)
    (f : Seq) (hf : Mem 0 f) (he : ∀ x : ℝ, eval f x = wave 1 (ψ x : ℂ)) :
    ResidueBound M f (residueConst*(1+Real.sqrt K/(M:ℝ))) := by
  have hper : Function.Periodic (fun x => waveR (ψ x)) 1 := by
    intro x
    change wave 1 (ψ (x+1):ℂ) = wave 1 (ψ x:ℂ)
    rw [← he (x+1), ← he x, Complex.ofReal_add, Complex.ofReal_one, eval_periodic]
  have hF (j : ℤ) : packetFourier ψ j = f j := by
    unfold packetFourier waveR
    simp_rw [← he, wave_flip j (Complex.conj_ofReal _)]
    exact hf.fourier le_rfl j
  intro b
  have h := (phase_residue_bound ψ d dd K M b hM hK hp hd hdd hcurv hper).2
  simpa only [hF, tsum_residue M hM b] using h

end KAM.II.Packet



