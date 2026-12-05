# Idea: certificados con pesos y marcadores de fin, calibrados con controles resueltos (sobreviviente 2)

**Estado:** cerrada (ronda 18, 2026-12-04): la clase no certifica el control resuelto más simple
**Frente:** método (certificados de terminación)

## De dónde sale
Segunda sobreviviente del filtro de ideas (`Ideas/filtro_ideas.md`, C5): autómatas con pesos que leen la palabra
entera con marcadores de fin (como los decisores WFAR de BB(5)). Ven el largo y trabajan sobre escrituras finitas, así
que ningún adversario computable del filtro los descartaba en principio. El filtro pedía un experimento de calibración:
antes de buscarlos para Collatz, ver si certifican problemas **resueltos**.

Controles:
- **C₀ = 𝔽₂[x]** (Hicks–Mullen–Yucas–Zavislak 2008): impar `f ↦ (x+1)f + 1`, par `f ↦ f/x`; en binario,
  `n ↦ n ⊕ 2n ⊕ 1` (sin acarreos). Toda órbita llega a 1.
- **Farkas (2005)**: `(n−1)/3` si `n ≡ 1 (3)`, `n/2` si `n ≡ 0, 2 (6)`, `(3n+1)/2` si `n ≡ 3, 5 (6)`. Toda órbita llega
  a 1 (en Lean: `farkas_convergent`).

## Resultados

1. **Potenciales por ventanas, exacto, C₀** (`scripts/s2_c0_window_lp.py`). `V = λ·largo + Σ f(ventanas de ancho w)`,
   con relleno de ceros a los dos lados (eso hace de marcadores de fin), `f ≥ 0`. Se pide `ΔV = −λ` en los pasos pares
   y `ΔV ≤ 0` en los impares, para **toda** palabra (LP por caminos sobre el transductor, sin muestras). Resultado:
   `λ* = 0` para `w = 2, …, 6`. No hay certificado.
2. **Por qué** (argumento, no sólo LP). La familia rala `2^d + 1` tarda exactamente `2d + 1` pasos en bajar de grado en
   C₀ (medido para `d ≤ 39`; en general el grado baja en a lo sumo `2d + 1` pasos y nunca sube más de 1). Durante esa
   meseta el largo no baja, y la masa de ventanas de una palabra con dos unos es `O(w)`. Un potencial que baja `ε` en
   cada paso par necesitaría `≈ d·ε` de masa: imposible para `d` grande. El argumento vale también para versiones
   amortizadas sobre bloques de largo fijo. Es la **barrera de localidad** de la ronda 6, ahora en un caso resuelto.
3. **Muestreado, varios controles** (`scripts/s2_window_lp_sampled.py`; un LP muestreado infactible prueba que no
   hay certificado de la clase). Paso a paso, con `λ = 1`: C₀ base 2: `ε* = −1` (`w = 2…5`); Farkas base 2: `ε* = −1`
   (`w = 2…5`); Farkas base 6: `ε* = −1, −0,73, −0,34` (`w = 2, 3, 4`; con `w = 5`, 7776 variables, el LP no terminó en 40 min: queda sin decidir si la tendencia llega a ε > 0).
4. **El tiempo de parada no es una serie racional** (`scripts/s2_hankel.py`). Rango de Hankel del tiempo de parada
   total (prefijos y sufijos de largo ≤ m): C₀ `3, 4, 6, 9, 14, 22, 35` (crece como φ^m); Collatz
   `3, 5, 8, 13, 22, 39, 70`. Ni siquiera en C₀ un autómata con pesos de dimensión fija calcula el tiempo de parada;
   un certificado tendría que ser una función de Lyapunov genuina, no el tiempo.
5. **Rasgos globales simples** (`scripts/s2_c0_features.py`): ninguna combinación lineal de grado, cantidad de unos,
   corridas, ceros finales de `f+1` y salto superior baja en cada paso de C₀ (LP infactible sobre todos los `f < 2^15`).

## Conclusión
La sobreviviente 2 queda cerrada como **débil en principio**: en sus formas accesibles (ventanas con marcadores, LP
exacto o muestreado, amortizadas o no, rasgos globales lineales) no certifica ni siquiera C₀, que se resuelve con una
cuenta de grado. Lo que sí resuelve C₀ (y Farkas) es un argumento estructural sobre el número entero, no un peso que se
lea localmente. Queda abierta sólo la clase general de autómatas con pesos no locales (que pueden medir, por ejemplo,
distancias entre unos), pero para ella no hay ningún control positivo, y el punto 4 muestra que no alcanza con imitar
el tiempo de parada.

## Literatura
- Hicks, Mullen, Yucas, Zavislak, *A polynomial analogue of the 3n+1 problem?*, Amer. Math. Monthly 115 (2008).
- Farkas, *Variants of the 3N+1 conjecture and multiplicative semigroups* (2005); ver `Collatz/Rewriting/Farkas.lean`.
- Decisores WFAR de BB(5): bbchallenge (2024).
