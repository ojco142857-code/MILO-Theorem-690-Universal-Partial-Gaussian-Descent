# Teorema #690 (MILO) — Descenso parcial universal en la rama positiva de $c = 2$ para $G_{\mathrm{eff}} = D \cdot G'$ ($N_3$)

# Theorem #690 (MILO) — Universal Partial Gaussian Descent on the Positive Branch of $c = 2$ for $G_{\mathrm{eff}} = D \cdot G'$ ($N_3$)

**Autor / Author:** Guillermo Antonio Rojas Avilés — Sistema MILO, Honda, Tolima, Colombia ([cuadradosmagicos3x3.com](https://cuadradosmagicos3x3.com/))  
**Identificador en el Índice Maestro MILO / MILO Master Index ID:** Teorema `#690` (`descenso_parcial_universal_rama_pos_c2`, Sección 8.28)  
**Verificación formal / Formal Verification:** Lean `4.36.0` + Mathlib (`rev fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) — `0` errors, `0` warnings, `0 sorry`, `0 sorryAx`, no `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## Español — Resumen Científico

### Resultado demostrado
En el análisis del Nivel $N_3$ (centros triprimos $E = L^2$, $L = p^a q^b r^c$) del problema abierto del cuadrado mágico primitivo $3 \times 3$ de nueve cuadrados enteros positivos distintos (`9/9`), una vez cerrado el régimen $G^2 < P$ de la rama de dos parejas coprimas ($c = 2$), los regímenes restantes (el Subcaso B cruzado con $D = G_q, G' = G_r$ y los tres sectores mixtos $G_{\mathrm{eff}} > G$) se gobiernan por una factorización de norma gaussiana $G_{\mathrm{eff}} = D \cdot G' = \tilde u^2 + F^2 z^2$ acoplada al vector cúbico perturbado
$$U_0 + i V_0 = (\tilde u + i \gamma F z)^3 + 4 i \gamma (D a_D + 2 F^3 z^2) z, \qquad U_0^2 + V_0^2 = C^2 (D n_D)$$
($\gamma^2 = 1$, $D \ne 0$).

El **Teorema \#690** (`descenso_parcial_universal_rama_pos_c2`) y sus corolarios estructurales certificados en este paquete demuestran incondicionalmente sobre $\mathbb{Z}$ que la multiplicación por $(\tilde u + i \gamma F z)$ produce una **cancelación gaussiana exacta** de los términos independientes de $D$ en ambas coordenadas, estableciendo simultáneamente:

1. **Rotación gaussiana exacta y norma descendida:** con $U_{1,D} = D (G')^2 - 8 F^2 G' z^2 - 4 F a_D z^2$ y $V_{1,D} = 4 \gamma \tilde u z (F G' + a_D)$,
   $$(\tilde u + i \gamma F z)(U_0 + i V_0) = D(U_{1,D} + i V_{1,D}), \qquad U_{1,D}^2 + V_{1,D}^2 = G' C^2 n_D,$$
   y dualmente $(\tilde u - i \gamma F z)(U_{1,D} + i V_{1,D}) = G'(U_0 + i V_0)$.
2. **Factorización diofántica maestra:**
   $$C^2 n_D - D^2 (G')^3 = 8 z^2 (3 F G' + 2 a_D)(D a_D + 2 F^3 z^2).$$
3. **Congruencias universales $\bmod 8$ y $\bmod 16$:**
   - Si $C^2 \equiv D^2 \equiv G' \equiv 1 \pmod 8$, entonces **$n_D \equiv 1 \pmod 8$**.
   - Si además $C^2 \equiv D^2 \equiv (G')^3 \equiv 1 \pmod{16}$ y $F, G'$ son impares, entonces $n_D \equiv 1 \pmod{16} \iff (2 \mid z \lor 2 \mid D a_D)$ y $n_D \equiv 9 \pmod{16} \iff (z, D, a_D \text{ todos impares})$.
4. **Congruencia $\bmod D$, ley de transferencia de divisores y obstrucción $D^2 \nmid N_*$:**
   $$D \mid \big(C^2 n_D - 16 F^3 z^4 (3 F G' + 2 a_D)\big),$$
   de modo que para todo $d_0 \mid D$ coprimo con $C^2$ y $16 F^3 z^4$, **$d_0 \mid n_D \iff d_0 \mid (3 F G' + 2 a_D)$**. En particular, si $F G'$ es impar y $|3 F G' + 2 a_D| < D$, resulta incondicionalmente **$D \nmid n_D$** ($D^2 \nmid N_*$).
5. **Cota estricta y degeneración $V_{1,D} = 0$:** si $D, G', F > 0$, $z \ne 0$ y $a_D \ge 0$, entonces **$C^2 n_D > D^2 (G')^3$**; si $a_D = -F G'$, entonces $V_{1,D} = 0$, $U_{1,D} = G'(D G' - 4 F^2 z^2)$ y $C^2 n_D = G'(D G' - 4 F^2 z^2)^2$.

### Alcance honesto
- **Certificado aquí:** Identidades exactas, leyes modulares ($\bmod 8$, $\bmod 16$, $\bmod D$), transferencia de divisores, dualidad por $G'$, cotas y consistencia no vacía (mediante tres testigos enteros explícitos) del descenso parcial en la rama positiva de $c = 2$ para todo $D \mid G_{\mathrm{eff}}$.
- **Sigue abierto:** El cierre global definitivo de los residuos asimétricos de $c = 2$ sobre la barrera, el resto del Nivel $N_3$ y el problema general $9/9$ ($\omega(E) \ge 4$) permanecen abiertos.

---

## English — Scientific Summary

### Main Result
In the Level $N_3$ analysis (three-prime centers $E = L^2$, $L = p^a q^b r^c$) of the open $3 \times 3$ magic square of nine distinct positive squares problem (`9/9`), the remaining regimes of the two-coprime-pair branch ($c = 2$) beyond $G^2 < P$ — namely Crossed Subcase B ($D = G_q, G' = G_r$) and all three mixed sectors ($G_{\mathrm{eff}} > G$) — satisfy a Gaussian norm splitting $G_{\mathrm{eff}} = D \cdot G' = \tilde u^2 + F^2 z^2$ coupled to the perturbed cubic Gaussian vector
$$U_0 + i V_0 = (\tilde u + i \gamma F z)^3 + 4 i \gamma (D a_D + 2 F^3 z^2) z, \qquad U_0^2 + V_0^2 = C^2 (D n_D)$$
($\gamma^2 = 1$, $D \ne 0$).

**MILO Theorem \#690** (`descenso_parcial_universal_rama_pos_c2`) and its accompanying Lean 4.36.0 + Mathlib formalization prove unconditionally over $\mathbb{Z}$ that multiplication by $(\tilde u + i \gamma F z)$ cancels all $D$-independent terms in both coordinates simultaneously, yielding:
1. **Exact Gaussian descent and dual recovery by $G'$:** $(\tilde u + i \gamma F z)(U_0 + i V_0) = D(U_{1,D} + i V_{1,D})$, $U_{1,D}^2 + V_{1,D}^2 = G' C^2 n_D$, and $(\tilde u - i \gamma F z)(U_{1,D} + i V_{1,D}) = G'(U_0 + i V_0)$.
2. **Master Diophantine factorization:** $C^2 n_D - D^2 (G')^3 = 8 z^2 (3 F G' + 2 a_D)(D a_D + 2 F^3 z^2)$.
3. **Universal $\bmod 8$ and $\bmod 16$ laws:** $n_D \equiv 1 \pmod 8$ whenever $C^2 \equiv D^2 \equiv G' \equiv 1 \pmod 8$, plus exact $\bmod 16$ classification ($n_D \equiv 1$ vs. $9 \pmod{16}$) when $C^2 \equiv D^2 \equiv (G')^3 \equiv 1 \pmod{16}$ and $F, G'$ are odd.
4. **Divisor transfer law and $D^2 \nmid N_*$ obstruction:** $d_0 \mid n_D \iff d_0 \mid (3 F G' + 2 a_D)$ for every $d_0 \mid D$ coprime to $C^2$ and $16 F^3 z^4$, forcing $D \nmid n_D$ whenever $F G'$ is odd and $|3 F G' + 2 a_D| < D$.
5. **Strict lower bound and $a_D = -F G'$ degeneration**, together with three explicit integer witnesses certifying non-vacuous consistency.

### Scope Disclaimer
This theorem provides an unconditional algebraic descent engine for the positive branch of $c = 2$ across every divisor $D \mid G_{\mathrm{eff}}$. The full Level $N_3$ closure and the general $3 \times 3$ magic square of squares problem ($\omega(E) \ge 4$) remain open.

---

## Contenido del paquete / Package Manifest (12 archivos / files)

| Archivo / File | Descripción / Description |
| :--- | :--- |
| `Articulo_Cientifico_Teorema_690.pdf` | Artículo científico compilado (PDF) / Compiled scientific paper |
| `Articulo_Cientifico_Teorema_690.tex` | Fuente LaTeX del artículo científico / LaTeX source of the paper |
| `Demostracion_Completa_Teorema_690.pdf` | Demostración completa paso a paso con testigos numéricos (PDF) / Full proof with witnesses |
| `Demostracion_Completa_Teorema_690.tex` | Fuente LaTeX de la demostración completa / LaTeX source of the full proof |
| `README.md` | Documentación científica bilingüe / Bilingual scientific documentation |
| `Teorema690DescensoParcial.lean` | Extracto exacto del Teorema `#690` (`Seccion8_28`) / Exact Theorem `#690` extract |
| `Teorema690DescensoParcialVerificado.lean` | Módulo Lake completo con 4 motores y Teorema Maestro / Full Lake module |
| `VERIFICACION_FINAL_LEAN.txt` | Bitácora completa de compilación y verificación / Full build & verification log |
| `verificacion_lean_registro.txt` | Registro de versión, comandos y `#print axioms` / Compiler version & axiom audit |
| `lakefile.lean` | Configuración del proyecto Lake / Lake project configuration |
| `lake-manifest.json` | Manifiesto fijado de dependencias Mathlib / Pinned Mathlib dependency manifest |
| `lean-toolchain` | Cadena de herramientas fijada (`leanprover/lean4:v4.36.0`) / Pinned Lean toolchain |

---

## Reproducción / Reproduction

Con `elan` y la caché de Mathlib (`v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):
```bash
lake exe cache get
lake build
```
Salida esperada de `#print axioms` / Expected `#print axioms` output:
```text
'MILO.Teorema690.descenso_parcial_universal_rama_pos_c2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MILO.Teorema690.dualidad_gaussiana_y_factor_Gp' depends on axioms: [propext, Classical.choice, Quot.sound]
'MILO.Teorema690.clasificacion_mod16_y_subcaso_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'MILO.Teorema690.cota_estricta_degeneracion_y_obstruccion_D2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MILO.Teorema690.testigos_diofanticos_consistencia_690' depends on axioms: [propext]
'MILO.Teorema690.teorema_690_maestro_descenso_parcial_c2' depends on axioms: [propext, Classical.choice, Quot.sound]
```
