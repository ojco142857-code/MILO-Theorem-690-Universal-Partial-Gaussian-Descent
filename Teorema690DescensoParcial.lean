import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3.Nivel3.Seccion8_28

/-!
# TEOREMA #690 DEL ÍNDICE MILO — DESCENSO PARCIAL UNIVERSAL EN RAMA POSITIVA DE `c = 2`
(`descenso_parcial_universal_rama_pos_c2`, Nivel `N3`, Sección 8.28)

* **Autor de la investigación MILO:** Guillermo Antonio Rojas Avilés (Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)
* **Identificador en el Índice Maestro MILO:** Teorema `#690` (`descenso_parcial_universal_rama_pos_c2`)
* **Fuente original:** `FORMAL_N3/AuditoriaSeccion8_28.lean` (líneas 501–609)
* **Entorno:** Lean 4.36.0 + Mathlib (0 `sorry`, 0 `sorryAx`, sin `native_decide`, solo axiomas estándar)

## Enunciado
Extracto autocontenido exacto del Teorema `#690` del sistema MILO: para toda factorización
`G_eff = D · G'` con `ut^2 + F^2 · z^2 = D · G'`, `D ≠ 0`, `gam^2 = 1` y ecuación de norma en
rama positiva `U0^2 + V0^2 = C^2 · (D · nD)`, demuestra simultáneamente:
1. Las dos identidades exactas de rotación gaussiana divisibles por `D` (`ut * U0 - gam * F * z * V0 = D * U1D`, `ut * V0 + gam * F * z * U0 = D * V1D`),
2. La ecuación de norma reducida `U1D^2 + V1D^2 = G' * C^2 * nD`,
3. La factorización diofántica maestra `C^2 * nD - D^2 * G'^3 = 8 * z^2 * (3 * F * G' + 2 * aD) * (D * aD + 2 * F^3 * z^2)`,
4. La congruencia incondicional `nD ≡ 1 (mod 8)` bajo `C^2 ≡ D^2 ≡ G' ≡ 1 (mod 8)`,
5. La congruencia modular `D ∣ C^2 * nD - 16 * F^3 * z^4 * (3 * F * G' + 2 * aD)`, y
6. La ley universal de transferencia de divisores `d0 ∣ nD ↔ d0 ∣ 3 * F * G' + 2 * aD` para todo `d0 ∣ D` coprimo con `C^2` y `16 * F^3 * z^4`.

Para los corolarios estructurales (dualidad por `G'`, clasificación exacta `mod 16`, cota estricta,
degeneración `aD = -F * G'`, obstrucción `D^2 ∤ N_*` y testigos numéricos certificados), véase
el módulo Lake `Teorema690DescensoParcialVerificado.lean`.
-/

/-- 3. Descenso parcial universal en rama positiva (`G_eff = D * G'`, `sd * sD = gam`),
    aplicable al Subcaso B (`D = G_q, G' = G_r`) y a todos los sectores mixtos `G_eff > G`. -/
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

#print axioms descenso_parcial_universal_rama_pos_c2

end CuadradosMagicos3x3.Nivel3.Seccion8_28
