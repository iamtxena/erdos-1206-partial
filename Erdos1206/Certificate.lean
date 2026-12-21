import Erdos1206.Nested

/-!
A concrete nested packing. Each list gives the scales of one row.
The order between rows is immaterial, since the certificate checks the
entire support. See scripts/nested_certificate.py for the search.
-/
namespace Erdos1206.Cofactors.Certificate
open Families

def multiples (a b c d : Nat) (scales : List Nat) : Rows :=
  scales.map fun t => (b*t,[(a*t,b*t),(c*t,d*t)])

def primes : List Nat := [2, 3, 5, 11, 13, 17, 19, 29, 41, 53, 59, 71]
def table : Rows :=
  multiples 1 12 9 10 [1, 2, 11, 13, 19, 38, 121, 143, 169, 205, 209, 247, 250, 264, 265, 361, 377, 435, 533, 625, 689, 710, 969, 990, 1083] ++
  multiples 2 16 9 15 [3, 22, 57, 59, 71, 81, 118, 142, 242, 270, 338, 384, 432, 507, 638, 800, 841] ++
  multiples 2 34 15 33 [2, 87, 225, 304, 318, 354, 361, 363] ++
  multiples 3 60 22 59 [1, 11, 59, 71, 81, 106, 116, 118, 121] ++
  multiples 8 53 29 50 [1, 2, 4, 11, 22, 29, 52, 59, 71, 80, 110, 121, 123, 143, 169, 187, 209, 213, 242] ++
  multiples 9 34 16 33 [9, 15, 29, 53, 58, 99, 104, 106, 108, 117, 190, 256, 260, 288, 295, 312, 355, 400] ++
  multiples 9 58 22 57 [220] ++
  multiples 10 27 19 24 [4, 16, 22, 29, 44, 53, 58, 59, 68, 75, 76, 81, 82, 85, 87, 95, 100, 106, 114, 116, 118, 123, 142, 159, 170, 174, 176, 195, 200, 212, 220, 236, 242, 261, 284, 297, 324, 342, 369, 374, 390, 464, 494] ++
  multiples 15 80 54 71 [1, 6, 12, 13, 19, 27, 99, 102, 125, 169] ++
  multiples 17 39 26 36 [1, 2, 8, 10, 11, 13, 17, 19, 20, 22, 25, 29, 32, 34, 38, 41, 45, 53, 59, 68, 71, 80, 81, 85, 110, 118, 121, 125, 142, 143, 152, 162, 169, 170, 176, 187, 209, 221, 232, 236, 242, 247, 250, 284, 289, 290, 295, 297] ++
  multiples 17 55 24 54 [5, 65, 145, 160, 205] ++
  multiples 26 156 123 125 [4, 9] ++
  multiples 27 165 100 152 [8, 13, 34, 50] ++
  multiples 51 82 64 75 [1, 2, 3, 4, 5, 8, 9, 11, 16, 17, 20, 22, 29, 33, 34, 38, 39, 41, 44, 51, 53, 55, 57, 59, 68, 71, 76, 81, 85, 87, 88, 95, 104, 106, 114, 116, 117, 118, 121, 123, 128, 144, 145, 152, 159, 162, 165]

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem primes_ok : goodPrimes primes := good_of_check (by decide +kernel)

theorem table_ok : Certified (primes.prod^13) table := by
  unfold Certified Valid Compatible
  decide +kernel

theorem table_nodup : (support (table.map Prod.snd)).Nodup :=
  nodup_of_distinct (k := 8) (by decide +kernel)

theorem table_gain :
    gain 1000000000 primes.prod (phi primes) (steps table) = 75424333 := by
  decide +kernel

theorem table_error :
    2^primes.length * ((steps table).map Prod.snd).sum = 1048576 := by
  decide +kernel

end Erdos1206.Cofactors.Certificate
