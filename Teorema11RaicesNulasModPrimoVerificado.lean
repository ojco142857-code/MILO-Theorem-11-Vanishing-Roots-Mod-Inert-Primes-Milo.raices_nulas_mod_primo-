import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Teorema11RaicesNulasModPrimo

namespace Milo

/-!
# Verificación estructural del Teorema #11 (`Milo.raices_nulas_mod_primo`)

Motores certificados:
1. `levantamiento_entero_raices_nulas`: puente `ZMod p → ℤ` (`p ∣ x^2 + y^2 → p ∣ x ∧ p ∣ y ∧ p^2 ∣ x^2 + y^2`).
2. `descenso_potencia_impar_primo_3mod4`: descenso a profundidad arbitraria `k : ℕ`
   (`p^(2k+1) ∣ x^2 + y^2 → p^(k+1) ∣ x ∧ p^(k+1) ∣ y ∧ p^(2k+2) ∣ x^2 + y^2`).
3. `descenso_pareja_magica_primo_3mod4`: aplicación directa a `x^2 + y^2 = 2e`
   (`p ∣ e → p ∣ x ∧ p ∣ y ∧ p^2 ∣ e`).
4. `contraste_primos_1mod4_y_necesidad_11`: contraejemplos no nulos en `p ∈ {2, 5, 13, 17}`.
5. `instancias_primos_inertes_11`: instancias concretas para `p ∈ {3, 7, 11, 19}`.
6. `teorema_11_maestro`: síntesis unificada del paquete.
-/

/-- Motor 1: Levantamiento entero del Teorema #11 (`p ∣ x^2 + y^2 → p ∣ x ∧ p ∣ y ∧ p^2 ∣ x^2 + y^2`). -/
theorem levantamiento_entero_raices_nulas {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (x y : ℤ) (h : (p : ℤ) ∣ x ^ 2 + y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ^ 2 ∣ x ^ 2 + y ^ 2 := by
  have hz : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
    have h0 : ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    simpa using h0
  obtain ⟨hx0, hy0⟩ := raices_nulas_mod_primo hp (x : ZMod p) (y : ZMod p) hz
  have hpx : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0
  have hpy : (p : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy0
  refine ⟨hpx, hpy, ?_⟩
  obtain ⟨u, rfl⟩ := hpx
  obtain ⟨v, rfl⟩ := hpy
  refine ⟨u ^ 2 + v ^ 2, ?_⟩
  ring

/-- Motor 2: Descenso de valoración a profundidad arbitraria `k`:
    toda potencia impar `p^(2k+1)` que divida a `x^2 + y^2` fuerza `p^(k+1) ∣ x, y` y `p^(2k+2) ∣ x^2 + y^2`. -/
theorem descenso_potencia_impar_primo_3mod4 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    ∀ k : ℕ, ∀ x y : ℤ,
      (p : ℤ) ^ (2 * k + 1) ∣ x ^ 2 + y ^ 2 →
      (p : ℤ) ^ (k + 1) ∣ x ∧ (p : ℤ) ^ (k + 1) ∣ y ∧ (p : ℤ) ^ (2 * k + 2) ∣ x ^ 2 + y ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro x y h
    simpa using levantamiento_entero_raices_nulas hp x y (by simpa using h)
  | succ j ih =>
    intro x y h
    have hp1 : (p : ℤ) ∣ x ^ 2 + y ^ 2 :=
      dvd_trans (dvd_pow_self (p : ℤ) (by omega)) h
    obtain ⟨hpx, hpy, _⟩ := levantamiento_entero_raices_nulas hp x y hp1
    obtain ⟨x1, rfl⟩ := hpx
    obtain ⟨y1, rfl⟩ := hpy
    have hne : (p : ℤ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hsub : (p : ℤ) ^ (2 * j + 1) ∣ x1 ^ 2 + y1 ^ 2 := by
      obtain ⟨q, hq⟩ := h
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ hne
      have hpow : (p : ℤ) ^ (2 * (j + 1) + 1) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * j + 1) := by ring
      calc (p : ℤ) ^ 2 * (x1 ^ 2 + y1 ^ 2) = ((p : ℤ) * x1) ^ 2 + ((p : ℤ) * y1) ^ 2 := by ring
        _ = (p : ℤ) ^ (2 * (j + 1) + 1) * q := hq
        _ = (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * j + 1) * q) := by rw [hpow]; ring
    obtain ⟨hx1, hy1, hsum1⟩ := ih x1 y1 hsub
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := hx1; refine ⟨u, ?_⟩; ring
    · obtain ⟨v, rfl⟩ := hy1; refine ⟨v, ?_⟩; ring
    · obtain ⟨w, hw⟩ := hsum1
      refine ⟨w, ?_⟩
      calc ((p : ℤ) * x1) ^ 2 + ((p : ℤ) * y1) ^ 2 = (p : ℤ) ^ 2 * (x1 ^ 2 + y1 ^ 2) := by ring
        _ = (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * j + 2) * w) := by rw [hw]
        _ = (p : ℤ) ^ (2 * (j + 1) + 2) * w := by ring

/-- Motor 3: Descenso sobre una pareja opuesta de un cuadrado mágico `x^2 + y^2 = 2e`:
    si `p ≡ 3 (mod 4)` divide al centro `e`, entonces `p ∣ x`, `p ∣ y` y `p^2 ∣ e`. -/
theorem descenso_pareja_magica_primo_3mod4 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (x y e : ℤ) (he : x ^ 2 + y ^ 2 = 2 * e) (hpe : (p : ℤ) ∣ e) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ^ 2 ∣ e := by
  have hsum : (p : ℤ) ∣ x ^ 2 + y ^ 2 := by
    rw [he]; exact dvd_mul_of_dvd_right hpe 2
  obtain ⟨hpx, hpy, hp2sum⟩ := levantamiento_entero_raices_nulas hp x y hsum
  refine ⟨hpx, hpy, ?_⟩
  rw [he] at hp2sum
  -- Como p ≡ 3 (mod 4), p es impar, luego p^2 divide a e cuando p^2 divide a 2*e
  obtain ⟨k, hk⟩ := hp2sum
  have h2k : (2 : ℤ) ∣ k := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (p : ℤ) = 2 * m + 1 := ⟨(p : ℤ) / 2, by omega⟩
    rw [hm] at hk
    refine ⟨e - (2 * m ^ 2 + 2 * m) * k, ?_⟩
    linarith [show (2 * m + 1) ^ 2 * k = (4 * m ^ 2 + 4 * m) * k + k by ring]
  obtain ⟨m, rfl⟩ := h2k
  refine ⟨m, ?_⟩
  linarith

/-- Motor 4: Necesidad de la hipótesis `p % 4 = 3`:
    contraejemplos no nulos de `x^2 + y^2 = 0` en `ZMod p` para `p ∈ {2, 5, 13, 17}`. -/
theorem contraste_primos_1mod4_y_necesidad_11 :
    ((1 : ZMod 2) ^ 2 + 1 ^ 2 = 0 ∧ (1 : ZMod 2) ≠ 0) ∧
    ((1 : ZMod 5) ^ 2 + 2 ^ 2 = 0 ∧ (1 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 0) ∧
    ((2 : ZMod 13) ^ 2 + 3 ^ 2 = 0 ∧ (2 : ZMod 13) ≠ 0 ∧ (3 : ZMod 13) ≠ 0) ∧
    ((1 : ZMod 17) ^ 2 + 4 ^ 2 = 0 ∧ (1 : ZMod 17) ≠ 0 ∧ (4 : ZMod 17) ≠ 0) := by
  decide

/-- Motor 5: Instancias concretas certificadas para los primeros cuatro primos inertes `3, 7, 11, 19`. -/
theorem instancias_primos_inertes_11 :
    (∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0) ∧
    (∀ x y : ZMod 7, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0) ∧
    (∀ x y : ZMod 11, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0) ∧
    (∀ x y : ZMod 19, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact fun x y h => raices_nulas_mod_primo (by decide) x y h
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact fun x y h => raices_nulas_mod_primo (by decide) x y h
  · have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact fun x y h => raices_nulas_mod_primo (by decide) x y h
  · have : Fact (Nat.Prime 19) := ⟨by decide⟩
    exact fun x y h => raices_nulas_mod_primo (by decide) x y h

/-- Teorema Maestro unificado del paquete del Teorema #11 (`Milo.raices_nulas_mod_primo`). -/
theorem teorema_11_maestro {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (x y e : ℤ) (he : x ^ 2 + y ^ 2 = 2 * e) (hpe : (p : ℤ) ∣ e) :
    ((x : ZMod p) = 0 ∧ (y : ZMod p) = 0) ∧
    ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ^ 2 ∣ e) := by
  have hd := descenso_pareja_magica_primo_3mod4 hp x y e he hpe
  exact ⟨⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hd.1,
          (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr hd.2.1⟩, hd⟩

#print axioms raices_nulas_mod_primo
#print axioms levantamiento_entero_raices_nulas
#print axioms descenso_potencia_impar_primo_3mod4
#print axioms descenso_pareja_magica_primo_3mod4
#print axioms contraste_primos_1mod4_y_necesidad_11
#print axioms instancias_primos_inertes_11
#print axioms teorema_11_maestro

end Milo
