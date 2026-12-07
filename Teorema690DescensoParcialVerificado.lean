import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

namespace MILO.Teorema690

/-!
# TEOREMA #690 DEL ÍNDICE MILO — CERTIFICACIÓN FORMAL COMPLETA Y COROLARIOS UNIVERSALES
(`descenso_parcial_universal_rama_pos_c2`, Nivel `N3`, Sección 8.28)

* **Autor de la investigación MILO:** Guillermo Antonio Rojas Avilés (Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)
* **Identificador en el Índice Maestro MILO:** Teorema `#690` (`descenso_parcial_universal_rama_pos_c2`)
* **Entorno:** Lean 4.36.0 + Mathlib (0 `sorry`, 0 `sorryAx`, sin `native_decide`, solo axiomas estándar)

## Arquitectura de verificación
1. **Teorema `#690` exacto (`descenso_parcial_universal_rama_pos_c2`):**
   Las 7 cláusulas originales de la Sección 8.28 sobre `G_eff = D · G'` en rama positiva de `c = 2`.
2. **Motor 1 (`dualidad_gaussiana_y_factor_Gp`):**
   Multiplicación exacta en `ℤ[i]` `(ut + i·gam·F·z) · (U0 + i·V0) = D · (U1D + i·V1D)`,
   rotación inversa `(ut - i·gam·F·z) · (U1D + i·V1D) = G' · (U0 + i·V0)`, divisibilidad exacta
   por `G'` y descenso de las coordenadas residuales `(K_A, L_A)`.
3. **Motor 2 (`clasificacion_mod16_y_subcaso_A`):**
   Clasificación exacta `mod 16` para `nD` bajo `C^2 ≡ D^2 ≡ G'^3 ≡ 1 (mod 16)` con `F, G'` impares,
   y recuperación exacta del descenso total del Subcaso A (`G' = 1`).
4. **Motor 3 (`cota_estricta_degeneracion_y_obstruccion_D2`):**
   Desigualdad estricta `D^2 · G'^3 < C^2 · nD` para `aD ≥ 0`, degeneración exacta `aD = -F · G'`
   (`V1D = 0`, `C^2 · nD = G' · (D · G' - 4 · F^2 · z^2)^2`) y obstrucción universal `D ∤ nD`
   (i.e. `D^2 ∤ N_*`) cuando `|3 · F · G' + 2 · aD| < D`.
5. **Motor 4 (`testigos_diofanticos_consistencia_690`):**
   Certificación formal de tres testigos enteros concretos (A, B, C) que verifican la consistencia
   no vacía de las hipótesis en ambos residuos `nD ≡ 1, 9 (mod 16)` y en ambos sentidos de la ley
   de transferencia `d0 ∣ nD ↔ d0 ∣ 3 · F · G' + 2 · aD`.
6. **Teorema Maestro (`teorema_690_maestro_descenso_parcial_c2`):**
   Ensamblaje unificado del descenso parcial universal en rama positiva de `c = 2`.
-/

/-! ### 0. Definiciones explícitas y Teorema `#690` exacto -/

/-- Primera coordenada previa al descenso: `Re((ut + i·gam·F·z)^3)`. -/
def U0Def (F ut z : ℤ) : ℤ :=
  ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)

/-- Segunda coordenada previa al descenso en rama positiva `sd * sD = +gam`. -/
def V0Def (D F ut z aD gam : ℤ) : ℤ :=
  gam * F * z * (3 * ut ^ 2 - F ^ 2 * z ^ 2) + 4 * gam * (D * aD + 2 * F ^ 3 * z ^ 2) * z

/-- Primera coordenada descendida por el divisor `D`. -/
def U1DDef (D Gp F z aD : ℤ) : ℤ :=
  D * Gp ^ 2 - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2

/-- Segunda coordenada descendida por el divisor `D`. -/
def V1DDef (Gp F ut z aD gam : ℤ) : ℤ :=
  4 * gam * ut * z * (F * Gp + aD)

/-- Teorema #690 del Índice Maestro MILO (enunciado y prueba exactos de la Sección 8.28). -/
theorem descenso_parcial_universal_rama_pos_c2
    (D Gp F C ut z aD gam nD : ℤ)
    (hD_ne : D ≠ 0) (hgam : gam ^ 2 = 1)
    (hGeq : ut ^ 2 + F ^ 2 * z ^ 2 = D * Gp)
    (hUVN : (ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)) ^ 2 +
      (gam * F * z * (3 * ut ^ 2 - F ^ 2 * z ^ 2) + 4 * gam * (D * aD + 2 * F ^ 3 * z ^ 2) * z) ^ 2 =
      C ^ 2 * (D * nD)) :
    let U0 := ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)
    let V0 := gam * F * z * (3 * ut ^ 2 - F ^ 2 * z ^ 2) + 4 * gam * (D * aD + 2 * F ^ 3 * z ^ 2) * z
    let U1D := D * Gp ^ 2 - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2
    let V1D := 4 * gam * ut * z * (F * Gp + aD)
    (ut * U0 - gam * F * z * V0 = D * U1D) ∧
    (ut * V0 + gam * F * z * U0 = D * V1D) ∧
    (U1D ^ 2 + V1D ^ 2 = Gp * C ^ 2 * nD) ∧
    (C ^ 2 * nD - D ^ 2 * Gp ^ 3 = 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2)) ∧
    (C ^ 2 % 8 = 1 → D ^ 2 % 8 = 1 → Gp % 8 = 1 → nD % 8 = 1) ∧
    (D ∣ C ^ 2 * nD - 16 * F ^ 3 * z ^ 4 * (3 * F * Gp + 2 * aD)) ∧
    (∀ d0 : ℤ, d0 ∣ D → IsCoprime d0 (C ^ 2) → IsCoprime d0 (16 * F ^ 3 * z ^ 4) →
      (d0 ∣ nD ↔ d0 ∣ 3 * F * Gp + 2 * aD)) := by
  dsimp only
  set U0 := ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)
  set V0 := gam * F * z * (3 * ut ^ 2 - F ^ 2 * z ^ 2) + 4 * gam * (D * aD + 2 * F ^ 3 * z ^ 2) * z
  set U1D := D * Gp ^ 2 - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2
  set V1D := 4 * gam * ut * z * (F * Gp + aD)
  have hut2 : ut ^ 2 = D * Gp - F ^ 2 * z ^ 2 := by linarith only [hGeq]
  have hrot1 : ut * U0 - gam * F * z * V0 = D * U1D := by
    dsimp only [U0, V0, U1D]
    calc
      ut * (ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)) -
          gam * F * z * (gam * F * z * (3 * ut ^ 2 - F ^ 2 * z ^ 2) + 4 * gam * (D * aD + 2 * F ^ 3 * z ^ 2) * z)
          = ut ^ 2 * (ut ^ 2 - 3 * F ^ 2 * z ^ 2) -
            gam ^ 2 * (F ^ 2 * z ^ 2 * (3 * ut ^ 2 - F ^ 2 * z ^ 2) + 4 * F * z ^ 2 * (D * aD + 2 * F ^ 3 * z ^ 2)) := by ring
      _ = D * (D * Gp ^ 2 - 8 * F ^ 2 * Gp * z ^ 2 - 4 * F * aD * z ^ 2) := by rw [hgam, hut2]; ring
  have hrot2 : ut * V0 + gam * F * z * U0 = D * V1D := by
    dsimp only [U0, V0, V1D]
    calc
      ut * (gam * F * z * (3 * ut ^ 2 - F ^ 2 * z ^ 2) + 4 * gam * (D * aD + 2 * F ^ 3 * z ^ 2) * z) +
          gam * F * z * (ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2))
          = 4 * gam * ut * z * (F * (ut ^ 2 + F ^ 2 * z ^ 2) + D * aD) := by ring
      _ = D * (4 * gam * ut * z * (F * Gp + aD)) := by rw [hGeq]; ring
  have hnorm_U1V1 : U1D ^ 2 + V1D ^ 2 = Gp * C ^ 2 * nD := by
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
    have hmul : D ^ 2 * (U1D ^ 2 + V1D ^ 2) = D ^ 2 * (Gp * C ^ 2 * nD) := by
      calc
        D ^ 2 * (U1D ^ 2 + V1D ^ 2) = (D * U1D) ^ 2 + (D * V1D) ^ 2 := by ring
        _ = (ut * U0 - gam * F * z * V0) ^ 2 + (ut * V0 + gam * F * z * U0) ^ 2 := by rw [hrot1, hrot2]
        _ = (ut ^ 2 + gam ^ 2 * F ^ 2 * z ^ 2) * (U0 ^ 2 + V0 ^ 2) := by ring
        _ = (D * Gp) * (C ^ 2 * (D * nD)) := by rw [hgam, one_mul, hGeq, hUVN]
        _ = D ^ 2 * (Gp * C ^ 2 * nD) := by ring
    exact mul_left_cancel₀ hD2 hmul
  have hfact : C ^ 2 * nD - D ^ 2 * Gp ^ 3 = 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2) := by
    have hmul : D * (C ^ 2 * nD - D ^ 2 * Gp ^ 3) = D * (8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2)) := by
      have hL : D * (C ^ 2 * nD) = U0 ^ 2 + V0 ^ 2 := by linarith only [hUVN]
      have hU : U0 ^ 2 = (D * Gp - F ^ 2 * z ^ 2) * (D * Gp - 4 * F ^ 2 * z ^ 2) ^ 2 := by
        dsimp only [U0]
        calc
          (ut * (ut ^ 2 - 3 * F ^ 2 * z ^ 2)) ^ 2 = ut ^ 2 * (ut ^ 2 - 3 * F ^ 2 * z ^ 2) ^ 2 := by ring
          _ = (D * Gp - F ^ 2 * z ^ 2) * (D * Gp - 4 * F ^ 2 * z ^ 2) ^ 2 := by rw [hut2]; ring
      have hV : V0 ^ 2 = z ^ 2 * (3 * F * D * Gp + 4 * F ^ 3 * z ^ 2 + 4 * D * aD) ^ 2 := by
        dsimp only [V0]
        calc
          (gam * F * z * (3 * ut ^ 2 - F ^ 2 * z ^ 2) + 4 * gam * (D * aD + 2 * F ^ 3 * z ^ 2) * z) ^ 2
              = gam ^ 2 * z ^ 2 * (F * (3 * ut ^ 2 - F ^ 2 * z ^ 2) + 4 * (D * aD + 2 * F ^ 3 * z ^ 2)) ^ 2 := by ring
          _ = z ^ 2 * (3 * F * D * Gp + 4 * F ^ 3 * z ^ 2 + 4 * D * aD) ^ 2 := by rw [hgam, hut2]; ring
      calc
        D * (C ^ 2 * nD - D ^ 2 * Gp ^ 3) = D * (C ^ 2 * nD) - D ^ 3 * Gp ^ 3 := by ring
        _ = U0 ^ 2 + V0 ^ 2 - D ^ 3 * Gp ^ 3 := by rw [hL]
        _ = (D * Gp - F ^ 2 * z ^ 2) * (D * Gp - 4 * F ^ 2 * z ^ 2) ^ 2 +
            z ^ 2 * (3 * F * D * Gp + 4 * F ^ 3 * z ^ 2 + 4 * D * aD) ^ 2 - D ^ 3 * Gp ^ 3 := by rw [hU, hV]
        _ = D * (8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2)) := by ring
    exact mul_left_cancel₀ hD_ne hmul
  have hnD_mod8 : C ^ 2 % 8 = 1 → D ^ 2 % 8 = 1 → Gp % 8 = 1 → nD % 8 = 1 := by
    intro hC8 hD8 hGp8
    have hGp2 : (Gp * Gp) % 8 = 1 := by rw [Int.mul_emod, hGp8]; rfl
    have hGp3 : Gp ^ 3 % 8 = 1 := by
      have : Gp ^ 3 = Gp * (Gp * Gp) := by ring
      rw [this, Int.mul_emod, hGp8, hGp2]; rfl
    have hDG3 : (D ^ 2 * Gp ^ 3) % 8 = 1 := by rw [Int.mul_emod, hD8, hGp3]; rfl
    have hmul : (C ^ 2 * nD) % 8 = nD % 8 := by rw [Int.mul_emod, hC8, one_mul, Int.emod_emod]
    have h8 : (C ^ 2 * nD - D ^ 2 * Gp ^ 3) % 8 = 0 := by
      have : C ^ 2 * nD - D ^ 2 * Gp ^ 3 = 8 * (z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2)) := by
        linarith only [hfact]
      rw [this]; omega
    have hsub : (C ^ 2 * nD - D ^ 2 * Gp ^ 3) % 8 = ((C ^ 2 * nD) % 8 - (D ^ 2 * Gp ^ 3) % 8) % 8 :=
      Int.sub_emod _ _ 8
    rw [hmul, hDG3] at hsub
    omega
  have hcongD : D ∣ C ^ 2 * nD - 16 * F ^ 3 * z ^ 4 * (3 * F * Gp + 2 * aD) := by
    refine ⟨D * Gp ^ 3 + 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * aD, ?_⟩
    linarith only [hfact]
  have htrans : ∀ d0 : ℤ, d0 ∣ D → IsCoprime d0 (C ^ 2) → IsCoprime d0 (16 * F ^ 3 * z ^ 4) →
      (d0 ∣ nD ↔ d0 ∣ 3 * F * Gp + 2 * aD) := by
    intro d0 hd0D hcopC hcop16
    have hd0_cong : d0 ∣ C ^ 2 * nD - 16 * F ^ 3 * z ^ 4 * (3 * F * Gp + 2 * aD) :=
      dvd_trans hd0D hcongD
    constructor
    · intro hd0n
      have h1 : d0 ∣ C ^ 2 * nD := dvd_mul_of_dvd_right hd0n _
      have h2 : d0 ∣ 16 * F ^ 3 * z ^ 4 * (3 * F * Gp + 2 * aD) := by
        have hs := dvd_sub h1 hd0_cong
        simpa [sub_sub_cancel] using hs
      exact hcop16.dvd_of_dvd_mul_left h2
    · intro hd0t
      have h1 : d0 ∣ 16 * F ^ 3 * z ^ 4 * (3 * F * Gp + 2 * aD) := dvd_mul_of_dvd_right hd0t _
      have h2 : d0 ∣ C ^ 2 * nD := by
        have ha := dvd_add hd0_cong h1
        simpa [sub_add_cancel] using ha
      exact hcopC.dvd_of_dvd_mul_left h2
  exact ⟨hrot1, hrot2, hnorm_U1V1, hfact, hnD_mod8, hcongD, htrans⟩

/-! ### 1. Motor 1: Dualidad gaussiana exacta, factor `G'` y descenso de coordenadas residuales -/

/-- Producto en `ℤ[i]` representado como `ℤ × ℤ`. -/
def gmulZ (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Motor 1: Identidad gaussiana directa `(ut + i·gam·F·z)(U0 + i·V0) = D(U1D + i·V1D)`,
    identidad inversa `(ut - i·gam·F·z)(U1D + i·V1D) = G'(U0 + i·V0)` con divisibilidad por `G'`,
    y descenso de las ecuaciones de encaje residual `(K_A, L_A) ↦ (X_{1,D}, Y_{1,D})`. -/
theorem dualidad_gaussiana_y_factor_Gp
    (D Gp F C ut z aD gam nD R I KA LA : ℤ)
    (hD_ne : D ≠ 0) (hC_ne : C ≠ 0) (hgam : gam ^ 2 = 1)
    (hGeq : ut ^ 2 + F ^ 2 * z ^ 2 = D * Gp)
    (hRI : R ^ 2 + I ^ 2 = (C * F) ^ 2)
    (hUVN : (U0Def F ut z) ^ 2 + (V0Def D F ut z aD gam) ^ 2 = C ^ 2 * (D * nD))
    (hKA : C ^ 2 * KA = R * U0Def F ut z + I * V0Def D F ut z aD gam)
    (hLA : C ^ 2 * LA = I * U0Def F ut z - R * V0Def D F ut z aD gam) :
    let U0 := U0Def F ut z
    let V0 := V0Def D F ut z aD gam
    let U1D := U1DDef D Gp F z aD
    let V1D := V1DDef Gp F ut z aD gam
    (gmulZ (ut, gam * F * z) (U0, V0) = (D * U1D, D * V1D)) ∧
    (gmulZ (ut, -(gam * F * z)) (U1D, V1D) = (Gp * U0, Gp * V0)) ∧
    (Gp ∣ ut * U1D + gam * F * z * V1D) ∧
    (Gp ∣ ut * V1D - gam * F * z * U1D) ∧
    (C ^ 2 * (ut * KA + gam * F * z * LA) = D * (R * U1D + I * V1D)) ∧
    (C ^ 2 * (ut * LA - gam * F * z * KA) = D * (I * U1D - R * V1D)) ∧
    (KA ^ 2 + LA ^ 2 = F ^ 2 * (D * nD)) ∧
    ((R * U1D + I * V1D) ^ 2 + (I * U1D - R * V1D) ^ 2 = C ^ 4 * (Gp * F ^ 2 * nD)) := by
  dsimp only
  set U0 := U0Def F ut z
  set V0 := V0Def D F ut z aD gam
  set U1D := U1DDef D Gp F z aD
  set V1D := V1DDef Gp F ut z aD gam
  have hmain := descenso_parcial_universal_rama_pos_c2 D Gp F C ut z aD gam nD hD_ne hgam hGeq hUVN
  obtain ⟨hrot1, hrot2, hnorm_U1V1, _, _, _, _⟩ := hmain
  change ut * U0 - gam * F * z * V0 = D * U1D at hrot1
  change ut * V0 + gam * F * z * U0 = D * V1D at hrot2
  change U1D ^ 2 + V1D ^ 2 = Gp * C ^ 2 * nD at hnorm_U1V1
  have hdir : gmulZ (ut, gam * F * z) (U0, V0) = (D * U1D, D * V1D) := by
    ext
    · exact hrot1
    · exact hrot2
  have hinv1 : ut * U1D + gam * F * z * V1D = Gp * U0 := by
    have hmul : D * (ut * U1D + gam * F * z * V1D) = D * (Gp * U0) := by
      calc
        D * (ut * U1D + gam * F * z * V1D)
            = ut * (D * U1D) + gam * F * z * (D * V1D) := by ring
        _ = ut * (ut * U0 - gam * F * z * V0) + gam * F * z * (ut * V0 + gam * F * z * U0) := by
              rw [hrot1, hrot2]
        _ = (ut ^ 2 + gam ^ 2 * F ^ 2 * z ^ 2) * U0 := by ring
        _ = (D * Gp) * U0 := by rw [hgam, one_mul, hGeq]
        _ = D * (Gp * U0) := by ring
    exact mul_left_cancel₀ hD_ne hmul
  have hinv2 : ut * V1D - gam * F * z * U1D = Gp * V0 := by
    have hmul : D * (ut * V1D - gam * F * z * U1D) = D * (Gp * V0) := by
      calc
        D * (ut * V1D - gam * F * z * U1D)
            = ut * (D * V1D) - gam * F * z * (D * U1D) := by ring
        _ = ut * (ut * V0 + gam * F * z * U0) - gam * F * z * (ut * U0 - gam * F * z * V0) := by
              rw [hrot1, hrot2]
        _ = (ut ^ 2 + gam ^ 2 * F ^ 2 * z ^ 2) * V0 := by ring
        _ = (D * Gp) * V0 := by rw [hgam, one_mul, hGeq]
        _ = D * (Gp * V0) := by ring
    exact mul_left_cancel₀ hD_ne hmul
  have hinv : gmulZ (ut, -(gam * F * z)) (U1D, V1D) = (Gp * U0, Gp * V0) := by
    ext
    · simp only [gmulZ]
      have : ut * U1D - -(gam * F * z) * V1D = ut * U1D + gam * F * z * V1D := by ring
      rw [this, hinv1]
    · simp only [gmulZ]
      have : ut * V1D + -(gam * F * z) * U1D = ut * V1D - gam * F * z * U1D := by ring
      rw [this, hinv2]
  have henc1 : C ^ 2 * (ut * KA + gam * F * z * LA) = D * (R * U1D + I * V1D) := by
    calc
      C ^ 2 * (ut * KA + gam * F * z * LA)
          = ut * (C ^ 2 * KA) + gam * F * z * (C ^ 2 * LA) := by ring
      _ = ut * (R * U0 + I * V0) + gam * F * z * (I * U0 - R * V0) := by rw [hKA, hLA]
      _ = R * (ut * U0 - gam * F * z * V0) + I * (ut * V0 + gam * F * z * U0) := by ring
      _ = R * (D * U1D) + I * (D * V1D) := by rw [hrot1, hrot2]
      _ = D * (R * U1D + I * V1D) := by ring
  have henc2 : C ^ 2 * (ut * LA - gam * F * z * KA) = D * (I * U1D - R * V1D) := by
    calc
      C ^ 2 * (ut * LA - gam * F * z * KA)
          = ut * (C ^ 2 * LA) - gam * F * z * (C ^ 2 * KA) := by ring
      _ = ut * (I * U0 - R * V0) - gam * F * z * (R * U0 + I * V0) := by rw [hKA, hLA]
      _ = I * (ut * U0 - gam * F * z * V0) - R * (ut * V0 + gam * F * z * U0) := by ring
      _ = I * (D * U1D) - R * (D * V1D) := by rw [hrot1, hrot2]
      _ = D * (I * U1D - R * V1D) := by ring
  have hnorm_KL : KA ^ 2 + LA ^ 2 = F ^ 2 * (D * nD) := by
    have hC4 : C ^ 4 ≠ 0 := pow_ne_zero 4 hC_ne
    have hmul : C ^ 4 * (KA ^ 2 + LA ^ 2) = C ^ 4 * (F ^ 2 * (D * nD)) := by
      calc
        C ^ 4 * (KA ^ 2 + LA ^ 2) = (C ^ 2 * KA) ^ 2 + (C ^ 2 * LA) ^ 2 := by ring
        _ = (R * U0 + I * V0) ^ 2 + (I * U0 - R * V0) ^ 2 := by rw [hKA, hLA]
        _ = (R ^ 2 + I ^ 2) * (U0 ^ 2 + V0 ^ 2) := by ring
        _ = (C * F) ^ 2 * (C ^ 2 * (D * nD)) := by rw [hRI, hUVN]
        _ = C ^ 4 * (F ^ 2 * (D * nD)) := by ring
    exact mul_left_cancel₀ hC4 hmul
  have hnorm_desc : (R * U1D + I * V1D) ^ 2 + (I * U1D - R * V1D) ^ 2 = C ^ 4 * (Gp * F ^ 2 * nD) := by
    calc
      (R * U1D + I * V1D) ^ 2 + (I * U1D - R * V1D) ^ 2
          = (R ^ 2 + I ^ 2) * (U1D ^ 2 + V1D ^ 2) := by ring
      _ = (C * F) ^ 2 * (Gp * C ^ 2 * nD) := by rw [hRI, hnorm_U1V1]
      _ = C ^ 4 * (Gp * F ^ 2 * nD) := by ring
  exact ⟨hdir, hinv, ⟨U0, hinv1⟩, ⟨V0, hinv2⟩, henc1, henc2, hnorm_KL, hnorm_desc⟩

/-! ### 2. Motor 2: Clasificación exacta `mod 16` universal y especialización al Subcaso A (`G' = 1`) -/

/-- Motor 2: Clasificación exacta `nD (mod 16)` cuando `C^2 ≡ D^2 ≡ G'^3 ≡ 1 (mod 16)` y `F, G'` impares,
    junto con la recuperación del descenso total del Subcaso A (`G' = 1`). -/
theorem clasificacion_mod16_y_subcaso_A
    (D Gp F C ut z aD gam nD : ℤ)
    (hD_ne : D ≠ 0) (hgam : gam ^ 2 = 1)
    (hGeq : ut ^ 2 + F ^ 2 * z ^ 2 = D * Gp)
    (hUVN : (U0Def F ut z) ^ 2 + (V0Def D F ut z aD gam) ^ 2 = C ^ 2 * (D * nD)) :
    -- (a) Clasificación exacta mod 16
    (C ^ 2 % 16 = 1 → D ^ 2 % 16 = 1 → Gp ^ 3 % 16 = 1 → F % 2 = 1 → Gp % 2 = 1 →
      (nD % 16 = 1 ↔ (z % 2 = 0 ∨ (D * aD) % 2 = 0)) ∧
      (nD % 16 = 9 ↔ (z % 2 = 1 ∧ D % 2 = 1 ∧ aD % 2 = 1))) ∧
    -- (b) Especialización exacta al Subcaso A (G' = 1)
    (Gp = 1 →
      (D - 4 * F * z ^ 2 * (2 * F + aD)) ^ 2 + (4 * gam * ut * z * (F + aD)) ^ 2 = C ^ 2 * nD ∧
      C ^ 2 * nD - D ^ 2 = 8 * z ^ 2 * (3 * F + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2)) := by
  have hmain := descenso_parcial_universal_rama_pos_c2 D Gp F C ut z aD gam nD hD_ne hgam hGeq hUVN
  obtain ⟨_, _, hnorm_U1V1, hfact, _, _, _⟩ := hmain
  constructor
  · intro hC16 hD16 hGp16 hF_odd hGp_odd
    have hDG16 : (D ^ 2 * Gp ^ 3) % 16 = 1 := by
      rw [Int.mul_emod, hD16, hGp16]; rfl
    have hCn16 : (C ^ 2 * nD) % 16 = nD % 16 := by
      rw [Int.mul_emod, hC16, one_mul, Int.emod_emod]
    have hdiff16 : (C ^ 2 * nD - D ^ 2 * Gp ^ 3) % 16 =
        (8 * (z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2))) % 16 := by
      have hrew : C ^ 2 * nD - D ^ 2 * Gp ^ 3 =
          8 * (z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2)) := by
        linarith only [hfact]
      rw [hrew]
    have hsub : (C ^ 2 * nD - D ^ 2 * Gp ^ 3) % 16 =
        ((C ^ 2 * nD) % 16 - (D ^ 2 * Gp ^ 3) % 16) % 16 := Int.sub_emod _ _ 16
    rw [hCn16, hDG16] at hsub
    set P3 := z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2)
    have h8P : (8 * P3) % 16 = 8 * (P3 % 2) := by omega
    have hmod_rel : (nD % 16 - 1) % 16 = 8 * (P3 % 2) := by
      rw [← hsub, hdiff16, h8P]
    -- Paridad de 3*F*Gp + 2*aD: siempre impar porque F y Gp son impares
    have h3_odd : (3 * F * Gp + 2 * aD) % 2 = 1 := by
      have hFG : (F * Gp) % 2 = 1 := by rw [Int.mul_emod, hF_odd, hGp_odd]; rfl
      have h3FG : (3 * (F * Gp)) % 2 = 1 := by rw [Int.mul_emod, hFG]; rfl
      have : 3 * F * Gp + 2 * aD = 3 * (F * Gp) + 2 * aD := by ring
      rw [this, Int.add_emod, h3FG]; omega
    -- Paridad de D*aD + 2*F^3*z^2 igual a paridad de D*aD
    have hDa_par : (D * aD + 2 * F ^ 3 * z ^ 2) % 2 = (D * aD) % 2 := by
      have : (2 * (F ^ 3 * z ^ 2)) % 2 = 0 := by omega
      have hrew : D * aD + 2 * F ^ 3 * z ^ 2 = D * aD + 2 * (F ^ 3 * z ^ 2) := by ring
      rw [hrew, Int.add_emod, this, add_zero, Int.emod_emod]
    -- Paridad de z^2 igual a paridad de z
    have hz2_par : (z ^ 2) % 2 = z % 2 := by
      rw [pow_two, Int.mul_emod]
      have hz_r : z % 2 = 0 ∨ z % 2 = 1 := by omega
      rcases hz_r with hz | hz <;> simp [hz]
    -- Paridad de P3
    have hP3_par : P3 % 2 = ((z % 2) * ((D * aD) % 2)) % 2 := by
      dsimp only [P3]
      rw [Int.mul_emod, Int.mul_emod (z ^ 2), hz2_par, h3_odd, mul_one, hDa_par, Int.emod_emod]
    have hDa_mul : (D * aD) % 2 = ((D % 2) * (aD % 2)) % 2 := Int.mul_emod D aD 2
    have hz_r : z % 2 = 0 ∨ z % 2 = 1 := by omega
    have hD_r : D % 2 = 0 ∨ D % 2 = 1 := by omega
    have ha_r : aD % 2 = 0 ∨ aD % 2 = 1 := by omega
    constructor
    · constructor
      · intro hn1
        have hP0 : P3 % 2 = 0 := by omega
        rw [hP3_par] at hP0
        rcases hz_r with hz0 | hz1
        · exact Or.inl hz0
        · right
          rw [hz1, one_mul, Int.emod_emod] at hP0
          exact hP0
      · intro hor
        have hP0 : P3 % 2 = 0 := by
          rw [hP3_par]
          rcases hor with hz0 | hDa0
          · simp [hz0]
          · simp [hDa0]
        omega
    · constructor
      · intro hn9
        have hP1 : P3 % 2 = 1 := by omega
        rw [hP3_par, hDa_mul] at hP1
        rcases hz_r with hz | hz <;> rcases hD_r with hD | hD <;> rcases ha_r with ha | ha <;>
          simp [hz, hD, ha] at hP1
        exact ⟨hz, hD, ha⟩
      · intro ⟨hz1, hD1, ha1⟩
        have hP1 : P3 % 2 = 1 := by
          rw [hP3_par, hDa_mul, hz1, hD1, ha1]; rfl
        omega
  · intro hGp1
    subst hGp1
    constructor
    · have h1 : D * (1 : ℤ) ^ 2 - 8 * F ^ 2 * 1 * z ^ 2 - 4 * F * aD * z ^ 2 =
          D - 4 * F * z ^ 2 * (2 * F + aD) := by ring
      have h2 : 4 * gam * ut * z * (F * 1 + aD) = 4 * gam * ut * z * (F + aD) := by ring
      have h3 : (1 : ℤ) * C ^ 2 * nD = C ^ 2 * nD := by ring
      rw [h1, h2, h3] at hnorm_U1V1
      exact hnorm_U1V1
    · simpa [one_mul, mul_one] using hfact

/-! ### 3. Motor 3: Cota estricta para `aD ≥ 0`, degeneración `aD = -F · G'` y obstrucción `D ∤ nD` -/

/-- Motor 3:
    (a) Cota inferior estricta `D^2 · G'^3 < C^2 · nD` siempre que `D > 0, G' > 0, F > 0, z ≠ 0, aD ≥ 0`;
    (b) Degeneración exacta `aD = -F · G'`: `V1D = 0`, `U1D = G' · (D · G' - 4 · F^2 · z^2)` y
        `C^2 · nD = G' · (D · G' - 4 · F^2 · z^2)^2`;
    (c) Obstrucción universal de doble divisibilidad `D ∤ nD` (i.e. `D^2 ∤ N_*`) cuando `F · G'` es impar,
        `|3 · F · G' + 2 · aD| < D` y `D` es coprimo con `C^2` y `16 · F^3 · z^4`. -/
theorem cota_estricta_degeneracion_y_obstruccion_D2
    (D Gp F C ut z aD gam nD : ℤ)
    (hD_ne : D ≠ 0) (hgam : gam ^ 2 = 1)
    (hGeq : ut ^ 2 + F ^ 2 * z ^ 2 = D * Gp)
    (hUVN : (U0Def F ut z) ^ 2 + (V0Def D F ut z aD gam) ^ 2 = C ^ 2 * (D * nD)) :
    (0 < D → 0 < Gp → 0 < F → z ≠ 0 → 0 ≤ aD → D ^ 2 * Gp ^ 3 < C ^ 2 * nD) ∧
    (aD = -(F * Gp) →
      V1DDef Gp F ut z aD gam = 0 ∧
      U1DDef D Gp F z aD = Gp * (D * Gp - 4 * F ^ 2 * z ^ 2) ∧
      C ^ 2 * nD = Gp * (D * Gp - 4 * F ^ 2 * z ^ 2) ^ 2) ∧
    (F % 2 = 1 → Gp % 2 = 1 →
      IsCoprime D (C ^ 2) → IsCoprime D (16 * F ^ 3 * z ^ 4) →
      -(D) < 3 * F * Gp + 2 * aD → 3 * F * Gp + 2 * aD < D →
      ¬ (D ∣ nD)) := by
  have hmain := descenso_parcial_universal_rama_pos_c2 D Gp F C ut z aD gam nD hD_ne hgam hGeq hUVN
  obtain ⟨_, _, _, hfact, _, _, htrans⟩ := hmain
  refine ⟨?_, ?_, ?_⟩
  · intro hD_pos hGp_pos hF_pos hz_ne haD_nn
    have hz2_pos : 0 < z ^ 2 := by positivity
    have hF3_pos : 0 < F ^ 3 := by positivity
    have hFGp_pos : 0 < F * Gp := mul_pos hF_pos hGp_pos
    have hDa_nn : 0 ≤ D * aD := mul_nonneg (le_of_lt hD_pos) haD_nn
    have h1 : 0 < 3 * F * Gp + 2 * aD := by nlinarith only [hFGp_pos, haD_nn]
    have h2 : 0 < D * aD + 2 * F ^ 3 * z ^ 2 := by nlinarith only [hDa_nn, hF3_pos, hz2_pos]
    have hprod : 0 < 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2) := by
      positivity
    linarith only [hfact, hprod]
  · intro haD
    subst haD
    refine ⟨?_, ?_, ?_⟩
    · simp only [V1DDef]; ring
    · simp only [U1DDef]; ring
    · have hrew : D ^ 2 * Gp ^ 3 + 8 * z ^ 2 * (3 * F * Gp + 2 * -(F * Gp)) * (D * -(F * Gp) + 2 * F ^ 3 * z ^ 2) =
          Gp * (D * Gp - 4 * F ^ 2 * z ^ 2) ^ 2 := by ring
      linarith only [hfact, hrew]
  · intro hF_odd hGp_odd hcopC hcop16 hlow hhigh hDn
    have hD_div : D ∣ 3 * F * Gp + 2 * aD := (htrans D (dvd_refl D) hcopC hcop16).mp hDn
    have h3_odd : (3 * F * Gp + 2 * aD) % 2 = 1 := by
      have hFG : (F * Gp) % 2 = 1 := by rw [Int.mul_emod, hF_odd, hGp_odd]; rfl
      have h3FG : (3 * (F * Gp)) % 2 = 1 := by rw [Int.mul_emod, hFG]; rfl
      have : 3 * F * Gp + 2 * aD = 3 * (F * Gp) + 2 * aD := by ring
      rw [this, Int.add_emod, h3FG]; omega
    have hne0 : 3 * F * Gp + 2 * aD ≠ 0 := by omega
    rcases hD_div with ⟨k, hk⟩
    have hk_ne0 : k ≠ 0 := by
      intro hk0; rw [hk0, mul_zero] at hk; exact hne0 hk
    have hD_pos : 0 < D := by omega
    have hcases : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases hcases with hk_neg | hk_pos
    · have : D * k ≤ -D := by nlinarith only [hD_pos, hk_neg]
      linarith only [hk, hlow, this]
    · have : D ≤ D * k := by nlinarith only [hD_pos, hk_pos]
      linarith only [hk, hhigh, this]

/-! ### 4. Motor 4: Testigos diofánticos enteros exactos (consistencia no vacía) -/

/-- Motor 4: Tres testigos enteros exactos verificando simultáneamente todas las hipótesis y
    conclusiones del Teorema `#690` en los regímenes `nD ≡ 9 (mod 16)` con `D ∣ nD` (Testigo A),
    `nD ≡ 1 (mod 16)` con `D ∣ nD` (Testigo B) y `nD ≡ 1 (mod 8)` con `D ∤ nD` (Testigo C). -/
theorem testigos_diofanticos_consistencia_690 :
    -- Testigo A: D=17, Gp=49, F=7, C=7, ut=28, z=1, aD=21, gam=1, nD=876265 (nD ≡ 9 mod 16, 17 ∣ nD)
    ((28 : ℤ) ^ 2 + 7 ^ 2 * 1 ^ 2 = 17 * 49 ∧
     (U0Def 7 28 1) ^ 2 + (V0Def 17 7 28 1 21 1) ^ 2 = 7 ^ 2 * (17 * 876265) ∧
     (U1DDef 17 49 7 1 21) ^ 2 + (V1DDef 49 7 28 1 21 1) ^ 2 = 49 * 7 ^ 2 * 876265 ∧
     (876265 : ℤ) % 16 = 9 ∧ (17 : ℤ) ∣ 876265 ∧ (17 : ℤ) ∣ (3 * 7 * 49 + 2 * 21)) ∧
    -- Testigo B: D=17, Gp=81, F=3, C=9, ut=36, z=3, aD=18, gam=1, nD=2434689 (nD ≡ 1 mod 16, 17 ∣ nD)
    ((36 : ℤ) ^ 2 + 3 ^ 2 * 3 ^ 2 = 17 * 81 ∧
     (U0Def 3 36 3) ^ 2 + (V0Def 17 3 36 3 18 1) ^ 2 = 9 ^ 2 * (17 * 2434689) ∧
     (U1DDef 17 81 3 3 18) ^ 2 + (V1DDef 81 3 36 3 18 1) ^ 2 = 81 * 9 ^ 2 * 2434689 ∧
     (2434689 : ℤ) % 16 = 1 ∧ (17 : ℤ) ∣ 2434689 ∧ (17 : ℤ) ∣ (3 * 3 * 81 + 2 * 18)) ∧
    -- Testigo C: D=5, Gp=17, F=3, C=7, ut=7, z=2, aD=7, gam=1, nD=29881 (nD ≡ 1 mod 8, 5 ∤ nD)
    ((7 : ℤ) ^ 2 + 3 ^ 2 * 2 ^ 2 = 5 * 17 ∧
     (U0Def 3 7 2) ^ 2 + (V0Def 5 3 7 2 7 1) ^ 2 = 7 ^ 2 * (5 * 29881) ∧
     (U1DDef 5 17 3 2 7) ^ 2 + (V1DDef 17 3 7 2 7 1) ^ 2 = 17 * 7 ^ 2 * 29881 ∧
     (29881 : ℤ) % 8 = 1 ∧ ¬ ((5 : ℤ) ∣ 29881) ∧ ¬ ((5 : ℤ) ∣ (3 * 3 * 17 + 2 * 7))) := by
  decide

/-! ### 5. Teorema Maestro del Logro `#690` -/

/-- Teorema Maestro del Logro `#690`: unifica el descenso parcial universal de la Sección 8.28
    en `G_eff = D · G'` (`c = 2`, rama positiva, aplicable al Subcaso B y a todos los sectores
    mixtos `G_eff > G`) junto con su dualidad gaussiana por `G'`, la clasificación exacta `mod 16`,
    la cota estricta para `aD ≥ 0`, la degeneración `aD = -F · G'` y la obstrucción `D ∤ nD`. -/
theorem teorema_690_maestro_descenso_parcial_c2
    (D Gp F C ut z aD gam nD : ℤ)
    (hD_ne : D ≠ 0) (hgam : gam ^ 2 = 1)
    (hGeq : ut ^ 2 + F ^ 2 * z ^ 2 = D * Gp)
    (hUVN : (U0Def F ut z) ^ 2 + (V0Def D F ut z aD gam) ^ 2 = C ^ 2 * (D * nD)) :
    let U0 := U0Def F ut z
    let V0 := V0Def D F ut z aD gam
    let U1D := U1DDef D Gp F z aD
    let V1D := V1DDef Gp F ut z aD gam
    -- 1. Descenso parcial exacto (Teorema #690)
    (ut * U0 - gam * F * z * V0 = D * U1D) ∧
    (ut * V0 + gam * F * z * U0 = D * V1D) ∧
    (U1D ^ 2 + V1D ^ 2 = Gp * C ^ 2 * nD) ∧
    (C ^ 2 * nD - D ^ 2 * Gp ^ 3 = 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2)) ∧
    -- 2. Congruencias mod 8, mod 16 y mod D + transferencia de divisores
    (C ^ 2 % 8 = 1 → D ^ 2 % 8 = 1 → Gp % 8 = 1 → nD % 8 = 1) ∧
    (C ^ 2 % 16 = 1 → D ^ 2 % 16 = 1 → Gp ^ 3 % 16 = 1 → F % 2 = 1 → Gp % 2 = 1 →
      (nD % 16 = 1 ↔ (z % 2 = 0 ∨ (D * aD) % 2 = 0)) ∧
      (nD % 16 = 9 ↔ (z % 2 = 1 ∧ D % 2 = 1 ∧ aD % 2 = 1))) ∧
    (D ∣ C ^ 2 * nD - 16 * F ^ 3 * z ^ 4 * (3 * F * Gp + 2 * aD)) ∧
    (∀ d0 : ℤ, d0 ∣ D → IsCoprime d0 (C ^ 2) → IsCoprime d0 (16 * F ^ 3 * z ^ 4) →
      (d0 ∣ nD ↔ d0 ∣ 3 * F * Gp + 2 * aD)) ∧
    -- 3. Cota estricta, degeneración V1D = 0 y obstrucción D^2 ∤ N_*
    (0 < D → 0 < Gp → 0 < F → z ≠ 0 → 0 ≤ aD → D ^ 2 * Gp ^ 3 < C ^ 2 * nD) ∧
    (aD = -(F * Gp) → V1D = 0 ∧ U1D = Gp * (D * Gp - 4 * F ^ 2 * z ^ 2) ∧
      C ^ 2 * nD = Gp * (D * Gp - 4 * F ^ 2 * z ^ 2) ^ 2) ∧
    (F % 2 = 1 → Gp % 2 = 1 →
      IsCoprime D (C ^ 2) → IsCoprime D (16 * F ^ 3 * z ^ 4) →
      -(D) < 3 * F * Gp + 2 * aD → 3 * F * Gp + 2 * aD < D → ¬ (D ∣ nD)) := by
  have h1 := descenso_parcial_universal_rama_pos_c2 D Gp F C ut z aD gam nD hD_ne hgam hGeq hUVN
  have h2 := clasificacion_mod16_y_subcaso_A D Gp F C ut z aD gam nD hD_ne hgam hGeq hUVN
  have h3 := cota_estricta_degeneracion_y_obstruccion_D2 D Gp F C ut z aD gam nD hD_ne hgam hGeq hUVN
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h2.1,
         h1.2.2.2.2.2.1, h1.2.2.2.2.2.2, h3.1, h3.2.1, h3.2.2⟩

#print axioms descenso_parcial_universal_rama_pos_c2
#print axioms dualidad_gaussiana_y_factor_Gp
#print axioms clasificacion_mod16_y_subcaso_A
#print axioms cota_estricta_degeneracion_y_obstruccion_D2
#print axioms testigos_diofanticos_consistencia_690
#print axioms teorema_690_maestro_descenso_parcial_c2

end MILO.Teorema690
