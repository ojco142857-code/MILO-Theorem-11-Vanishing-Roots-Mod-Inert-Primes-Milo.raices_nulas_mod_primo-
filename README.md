# Teorema #11 de MILO — Anulación de Raíces Módulo Primos $p \equiv 3 \pmod 4$ (`Milo.raices_nulas_mod_primo`)

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Fecha / Date:** 2026-12-22  
**Referencia en el Índice Maestro de MILO:** Teorema `#11` (`Milo.raices_nulas_mod_primo`, sección `N1--N2 / Base`, archivo fuente `FORMAL/CentroYCobertura.lean`, líneas 26–35).

---

## Resumen científico (Español)

En el estudio de los cuadrados mágicos $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos, distintos y primitivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, ocho sumas mágicas iguales a $3E$), el **Teorema `#11` de MILO** (`Milo.raices_nulas_mod_primo`) constituye el primer paso del descenso aritmético por primos inertes $p \equiv 3 \pmod 4$:
$$\text{si } p \text{ es primo, } p \equiv 3 \pmod 4 \text{ y } x^2 + y^2 = 0 \text{ en } \mathbb{Z}/p\mathbb{Z}, \text{ entonces } x = 0 \text{ y } y = 0.$$

Este paquete autocontenido certifica en **Lean 4.36.0 + Mathlib** y en **SymPy 1.14.0** el extracto fiel del Teorema `#11` junto con cinco motores estructurales:
1. **Levantamiento entero** (`levantamiento_entero_raices_nulas`): $p \mid x^2 + y^2 \implies p \mid x \land p \mid y \land p^2 \mid x^2 + y^2$.
2. **Descenso a profundidad arbitraria** (`descenso_potencia_impar_primo_3mod4`): para todo $k \in \mathbb{N}$, $p^{2k+1} \mid x^2 + y^2 \implies p^{k+1} \mid x \land p^{k+1} \mid y \land p^{2k+2} \mid x^2 + y^2$ (paridad universal de $v_p(x^2+y^2)$).
3. **Descenso sobre una pareja mágica $x^2 + y^2 = 2e$** (`descenso_pareja_magica_primo_3mod4`): si $p \equiv 3 \pmod 4$ divide al centro $e$, entonces $p \mid x$, $p \mid y$ y $p^2 \mid e$.
4. **Necesidad exacta de $p \equiv 3 \pmod 4$** (`contraste_primos_1mod4_y_necesidad_11`): contraejemplos no nulos en $p \in \{2, 5, 13, 17\}$.
5. **Instancias concretas de primos inertes** (`instancias_primos_inertes_11`): certificación explícita para $p \in \{3, 7, 11, 19\}$ y síntesis en `teorema_11_maestro`.

### Delimitación honesta del alcance
El Teorema `#11` y sus motores cierran incondicionalmente el mecanismo de descenso por primos inertes $p \equiv 3 \pmod 4$ en sumas de dos cuadrados y en parejas opuestas $x^2 + y^2 = 2e$. No cierran por sí solos el nivel $N_3$ ni el problema abierto $9/9$ para centros con $\omega(E) \ge 4$ factores primos congruentes con $1 \pmod 4$.

---

## Scientific Summary (English)

In the $3 \times 3$ magic square of squares problem ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, nine distinct primitive entries, eight equal magic sums $3E$), **Theorem `#11` of MILO** (`Milo.raices_nulas_mod_primo`) establishes the first step of the descent by inert primes $p \equiv 3 \pmod 4$: if $x^2 + y^2 = 0$ in $\mathbb{Z}/p\mathbb{Z}$, then $x = 0$ and $y = 0$.

This self-contained package formally verifies in **Lean 4.36.0 + Mathlib** (zero `sorry`, zero `sorryAx`, no `native_decide`, standard axioms only) and in **SymPy 1.14.0** the pure theorem plus five structural engines: integer lifting (`levantamiento_entero_raices_nulas`), arbitrary-depth odd-power descent (`descenso_potencia_impar_primo_3mod4`), magic-pair descent on $x^2 + y^2 = 2e$ (`descenso_pareja_magica_primo_3mod4`), sharpness counterexamples for $p \in \{2, 5, 13, 17\}$ (`contraste_primos_1mod4_y_necesidad_11`), and explicit inert-prime instances for $p \in \{3, 7, 11, 19\}$ (`instancias_primos_inertes_11`).

---

## Contenido del paquete (12 archivos exactos)

| # | Archivo | Descripción |
|---:|---|---|
| 1 | `Articulo_Cientifico_Teorema_11.pdf` | Artículo científico autocontenido (A4, márgenes 2.5 cm, 0 desbordamientos). |
| 2 | `Articulo_Cientifico_Teorema_11.tex` | Fuente LaTeX del artículo científico. |
| 3 | `Demostracion_Completa_Teorema_11.pdf` | Demostración paso a paso completa y autocontenida (A4, márgenes 2.5 cm). |
| 4 | `Demostracion_Completa_Teorema_11.tex` | Fuente LaTeX de la demostración completa. |
| 5 | `README.md` | Documentación científica bilingüe (Español / English). |
| 6 | `Teorema11RaicesNulasModPrimo.lean` | Extracto puro en Lean 4.36.0 del Teorema `#11` (`Milo.raices_nulas_mod_primo`). |
| 7 | `Teorema11RaicesNulasModPrimoVerificado.lean` | Objetivo Lake con los 5 motores estructurales y `teorema_11_maestro`. |
| 8 | `VERIFICACION_FINAL_LEAN.txt` | Resumen de certificación formal y auditoría de axiomas. |
| 9 | `verificacion_lean_registro.txt` | Registro completo de salida de Lean 4.36.0 (`EXIT_CODE = 0`). |
| 10 | `lakefile.lean` | Configuración Lake para Lean 4.36.0 + Mathlib. |
| 11 | `lake-manifest.json` | Manifiesto exacto de dependencias (`"name": "Teorema11RaicesNulasModPrimo"`). |
| 12 | `lean-toolchain` | Versión fijada del compilador (`leanprover/lean4:v4.36.0`). |

## Reproducción local

```bash
lake build
```
