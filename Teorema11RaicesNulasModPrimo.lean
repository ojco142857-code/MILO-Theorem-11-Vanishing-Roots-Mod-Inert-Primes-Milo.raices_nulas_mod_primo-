import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring

namespace Milo

/-- Teorema #11 del Índice Maestro de MILO (`FORMAL/CentroYCobertura.lean`, L26–L35):
    Primer paso del descenso: dos cuadrados opuestos módulo un primo 3 mod 4 se anulan. -/
theorem raices_nulas_mod_primo {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (x y : ZMod p) (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hxy : x ^ 2 = -y ^ 2 := calc
    x ^ 2 = (x ^ 2 + y ^ 2) - y ^ 2 := by ring
    _ = -y ^ 2 := by rw [h, zero_sub]
  constructor
  · by_contra hx
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq hx hxy) hp
  · by_contra hy
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy hxy) hp

#print axioms raices_nulas_mod_primo

end Milo
