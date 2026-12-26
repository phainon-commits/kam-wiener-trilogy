import KAM.I.ShellRowsJetMode
import Mathlib.Tactic.LinearCombination
/-! Substitution of the common nilpotent scalar into time coefficients. -/
noncomputable section
namespace KAM.I.Shell.Temporal
open Coeff.Laurent
open Strip (spike conv mode)
open KAM.I.Jet

variable {n : ℕ} {a b : Coeffs}

abbrev RingAt (n : ℕ) := Modes (Coeff.Jet ℂ n)

def finite (a : Coeffs) : Prop := ∀ i, FiniteModes (a i)
def atom (n : ℕ) (f : Strip.Seq) : RingAt n := scalarMap (embedScalar n) (encode f)
def sub (T : RingAt n) : ℕ → Coeffs → RingAt n :=
  Nat.rec (motive := fun _ => Coeffs → RingAt n)
    (fun _ => 0) (fun _ recFn a => atom n (a 0) + T * recFn (shift a))

theorem sub_step (T : RingAt n) (d : ℕ) (a : Coeffs) :
    sub T (d+1) a = atom n (a 0) + T * sub T d (shift a) := rfl

theorem finite.tail (ha : finite a) : finite (shift a) := fun i => ha (i+1)

theorem finite.product (ha : finite a) (hb : finite b) : finite (mulCoeff a b) :=
  fun j => FiniteModes.sum _ _ (fun i => (ha i).mul (hb (j-i)))

theorem sub_add (T : RingAt n) (d : ℕ) (ha : finite a) (hb : finite b) :
    sub T d (a+b) = sub T d a + sub T d b := by
  induction d generalizing a b with
  | zero => simp [sub]
  | succ d ih =>
    rw [sub_step,sub_step,sub_step,show shift (a+b) = shift a + shift b by rfl,ih ha.tail hb.tail]
    simp only [atom,Pi.add_apply,encode_add (ha 0) (hb 0),map_add]
    ring

theorem sub_left (T : RingAt n) (d : ℕ) {f : Strip.Seq} (hf : FiniteModes f)
    (hb : finite b) :
    sub T d (fun j => conv f (b j)) = atom n f * sub T d b := by
  induction d generalizing b with
  | zero => simp [sub]
  | succ d ih =>
    rw [sub_step,sub_step,show shift (fun j => conv f (b j)) =
      (fun j => conv f (shift b j)) by rfl,ih hb.tail]
    simp only [atom,encode_mul hf (hb 0),map_mul]
    ring

theorem sub_trunc (T x : RingAt n) (d : ℕ) (hx : x * T^d = 0) (b : Coeffs) :
    x * sub T (d+1) b = x * sub T d b := by
  induction d generalizing b x with
  | zero =>
    rw [pow_zero,mul_one] at hx
    simp [hx]
  | succ d ih =>
    have hh := ih (x*T) (by rwa [mul_assoc,← pow_succ']) (shift b)
    rw [sub_step T (d+1),sub_step T d b]
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc,hh]

theorem sub_product (T x : RingAt n) (d : ℕ) (hx : x*T^d=0) (ha : finite a)
    (hb : finite b) :
    x * sub T d (mulCoeff a b) = x * sub T d a * sub T d b := by
  induction d generalizing x a with
  | zero => simp [sub]
  | succ d ih =>
    have hx' : x*T*T^d = 0 := by rwa [mul_assoc,← pow_succ']
    have he : shift (mulCoeff a b) = (fun j => conv (a 0) (shift b j)) +
        mulCoeff (shift a) b := funext (mulCoeff_succ a b)
    have hc : finite (fun j => conv (a 0) (shift b j)) := fun j =>
      (ha 0).mul (hb (j+1))
    have h' := ih (x*T) hx' ha.tail
    have htr := sub_trunc T (x*T) d hx' b
    have hm : atom n (conv (a 0) (b 0)) = atom n (a 0) * atom n (b 0) := by
      rw [atom,encode_mul (ha 0) (hb 0),map_mul]; rfl
    rw [sub_step,he,mulCoeff_zero,hm,sub_add T d hc (ha.tail.product hb),
      sub_left T d (ha 0) hb.tail,sub_step T d a,sub_step T d b]
    rw [sub_step T d b] at htr
    linear_combination h' - sub T d (shift a) * htr

end KAM.I.Shell.Temporal
