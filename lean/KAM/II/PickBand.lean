import KAM.II.PickAverage
import KAM.II.TailCore

/-! A reverse Fourier index selects a genuine nonnegative carrier
in the admissible congruence class. -/
noncomputable section
namespace KAM.II.Pick
open I I.Strip Transfer Packet
open Wiener (indices)

def radius (k q : ℕ) := (k:ℝ)/(10*q)
def index (i q : ℕ) (n : ℤ) := ((i:ℤ)-(q:ℤ)*n).toNat

variable {P k q i L : ℕ} {n : ℤ} {F : ℕ → Strip.Seq} {ψ : ℝ → ℝ}

theorem selected_index (hq : 0 < q) (hl : 2*k ≤ i) (hu : i ≤ 3*k) (hd : P ∣ i)
    (hn : n ∈ indices ⌊radius k q⌋₊) :
    let j := index i q n
    (i:ℤ)-j = q*n ∧ j ∈ carriers (Nat.gcd q P) k ∧ selected P j i := by
  have he : |(n:ℝ)| ≤ (k:ℝ)/(10*q) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact (Nat.cast_le.mpr ((Wiener.mem_indices ..).mp hn)).trans (Nat.floor_le (by
      unfold radius
      positivity))
  have ht : |(q:ℝ)*n| ≤ (k:ℝ)/10 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    rw [le_div_iff₀ (by positivity)] at he
    linarith only [he]
  have hl' : 2*(k:ℝ) ≤ i := by exact_mod_cast hl
  have hu' : (i:ℝ) ≤ 3*k := by exact_mod_cast hu
  have hp : 0 ≤ (i:ℤ)-(q:ℤ)*n := by
    exact_mod_cast (show 0 ≤ (i:ℝ)-(q:ℝ)*n by
      linarith only [hl',(abs_le.mp ht).2,Nat.cast_nonneg (α := ℝ) k])
  let j := index i q n
  have hj : (j:ℤ) = (i:ℤ)-(q:ℤ)*n := Int.toNat_of_nonneg hp
  have hj' : (j:ℝ) = (i:ℝ)-(q:ℝ)*n := by exact_mod_cast hj
  have hk : (k:ℝ) ≤ j := by linarith [hl',(abs_le.mp ht).2,Nat.cast_nonneg (α := ℝ) k]
  have hm : (j:ℝ) ≤ 4*k := by linarith [hu',(abs_le.mp ht).1,Nat.cast_nonneg (α := ℝ) k]
  have hg : ((Nat.gcd q P:ℕ):ℤ) ∣ j := by
    rw [hj]
    exact dvd_sub (by exact_mod_cast (Nat.gcd_dvd_right q P).trans hd)
      (dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_left q P) _)
  refine ⟨by change (i:ℤ)-j=_;rw [hj,sub_sub_cancel],
    mem_carriers.mpr ⟨by exact_mod_cast hk,by exact_mod_cast hm,by exact_mod_cast hg⟩,
    ?_,by exact_mod_cast hd⟩
  change |((i:ℤ):ℝ)-j| ≤ (j:ℝ)/10
  rw [Int.cast_natCast,hj',sub_sub_cancel]
  linarith

theorem select_injective (hq : 0 < q) (hl : 2*k ≤ i) (hu : i ≤ 3*k) (hd : P ∣ i) :
    Set.InjOn (index i q) (indices ⌊radius k q⌋₊ : Set ℤ) := by
  intro n hn m hm he
  apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by positivity)
  rw [← (selected_index hq hl hu hd hn).1,← (selected_index hq hl hu hd hm).1,he]

def Backward (q i : ℕ) (ψ : ℝ → ℝ) (F : ℕ → Strip.Seq) : Prop :=
  ∀ L : ℕ, (L:ℂ) * (if (q:ℤ) ∣ (i:ℤ)-(L:ℤ) then packetFourier ψ
    (((i:ℤ)-(L:ℤ))/(q:ℤ)) else 0) = (i:ℂ) * F L i

theorem reverse_cell (h : Backward q i ψ F) (hk : 0 < k) (hq : 0 < q)
    (hl : 2*k ≤ i) (hu : i ≤ 3*k) (hd : P ∣ i)
    (hn : n ∈ indices ⌊radius k q⌋₊) :
    ‖packetFourier ψ n‖ ≤ 3 * pick P (index i q n) (F (index i q n)) i := by
  obtain ⟨he,hj,hs⟩ := selected_index hq hl hu hd hn
  have hl' := (mem_carriers.mp hj).1
  have hn' := congrArg norm (h (index i q n))
  rw [he,if_pos (dvd_mul_right _ _),Int.mul_ediv_cancel_left _ (by positivity),
    norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at hn'
  rw [pick,if_pos hs]
  have hi : (i:ℝ) ≤ 3*(index i q n:ℝ) := by exact_mod_cast (show i ≤ 3*index i q n by omega)
  have hx : 0 < (index i q n:ℝ) := Nat.cast_pos.mpr (hk.trans_le hl')
  apply le_of_mul_le_mul_left _ hx
  rw [hn']
  exact (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans_eq (by ring)

theorem reverse_sum (h : Backward q i ψ F) (hk : 0 < k) (hq : 0 < q)
    (hl : 2*k ≤ i) (hu : i ≤ 3*k) (hd : P ∣ i) :
    (∑ n ∈ indices ⌊radius k q⌋₊, ‖packetFourier ψ n‖) ≤
      3 * ∑ L ∈ carriers (Nat.gcd q P) k, pick P L (F L) i := by
  let S := indices ⌊radius k q⌋₊
  have hs : S.image (index i q) ⊆ carriers (Nat.gcd q P) k := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
    exact (selected_index hq hl hu hd hn).2.1
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => mul_nonneg (by norm_num) (pick_nn ..)))
  rw [Finset.sum_image (select_injective hq hl hu hd)]
  exact Finset.sum_le_sum fun n hn => reverse_cell h hk hq hl hu hd hn

end KAM.II.Pick
