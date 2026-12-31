import Crypto.Curve.General

/-!
# Examples of numbers and of a small binary field

What FIPS 186-5 and SM2's first part compute by hand.
-/

namespace Crypto.Test.Examples.Numbers

open Crypto

/-- spec 063 FR19: the Jacobi symbol of 5 and 3439601197 is -1, by way of that of 2 and 5, which is -1, and that of 0 and 1, which is 1 (see FIPS 186-5, B.5; FIPS 186-4, C.5). -/
theorem jacobi_example :
    Number.split 5 = (0, 5) ∧ 3439601197 % 5 = 2 ∧ Number.split 2 = (1, 1) ∧ 5 % 1 = 0 ∧ Number.jacobi 0 1 = 1 ∧ Number.jacobi 2 5 = -1 ∧ Number.jacobi 5 3439601197 = -1 := by
  decide +kernel

/-- The field of 32 elements by the polynomial with the exponents 5, 2 and 0. -/
def field : Ec.BaseField := .binary 5 (BinaryPolynomial.ofExponents [5, 2, 0])

/-- spec 063 FR19: the field of 32 elements (see GB/T 32918.1, A.2.1.1, example 4): each number below 32 is one of its elements, x is a generator, and its powers from 0 to 31 are these. -/
theorem field_of_32 :
    field.order = 32 ∧ (List.range 32).map (field.decode <| ofNatBE 1 ·) = (List.range 32).map some ∧
      (List.range 31).foldl (fun powers _ => powers ++ [field.mul (powers.getLastD 0) 0b00010]) [0b00001] =
        [0b00001, 0b00010, 0b00100, 0b01000, 0b10000, 0b00101, 0b01010, 0b10100, 0b01101, 0b11010, 0b10001, 0b00111, 0b01110, 0b11100, 0b11101, 0b11111, 0b11011, 0b10011, 0b00011, 0b00110,
          0b01100, 0b11000, 0b10101, 0b01111, 0b11110, 0b11001, 0b10111, 0b01011, 0b10110, 0b01001, 0b10010, 0b00001] := by
  decide +kernel

/-- spec 063 FR19: the inverse of an element is its power q - 2, in the field of 32 elements and in that of 31 (see SP 800-186, E.4). -/
theorem inverse_is_a_power :
    [field, .prime 31].all (fun F => (List.range F.order).all fun x => x = 0 || F.inv x == (List.range (F.order - 3)).foldl (fun power _ => F.mul power x) x) = true := by
  decide +kernel

end Crypto.Test.Examples.Numbers
