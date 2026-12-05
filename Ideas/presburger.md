# Idea: barrera de Presburger (funciones de rango definibles sin producto)

**Estado:** probada y en Lean (ronda 18, 2026-12-04), `Collatz/Presburger.lean`
**Frente:** barreras (qué métodos no pueden funcionar)

## Enunciado
Una prueba de terminación estándar de `T` es una **función de rango** `f : ℕ → ℕ` con `f (T n) < f n` para todo
`n ≥ N`. Collatz equivale a que exista una (el tiempo de parada sirve).

**Teorema (`Collatz.PresburgerBarrier.no_presburger_ranking`).** Si el gráfico de `f` es definible en la aritmética de
Presburger (`0, 1, +, =`, con parámetros), no vale `f (T n) < f n` para todo `n ≥ N`.

## Prueba
1. Ginsburg–Spanier (en Mathlib: `presburger.definable_iff_isSemilinearSet`): el gráfico es semilineal, y por lo tanto
   unión finita de conjuntos lineales **propios** `a + closure t`, con `t` linealmente independiente.
2. Como es un gráfico, cada `t` tiene a lo sumo un vector (`card_le_one`): dos generadores `v ≠ w` darían los puntos
   `a + (w 0)·v` y `a + (v 0)·w`, con la misma abscisa, y por ser gráfico serían iguales, contra la independencia. Así
   que cada pieza es un punto o un rayo `a + k·v`, y sobre un rayo `f` es creciente en `k`.
3. La sombra de `−1`: `P` = producto de los pasos `v 0`, `x₀ = 2PM − 1` con `M` grande. Entonces
   `T (T x₀) = x₀ + PM`, que cae en el **mismo rayo** que `x₀` y más arriba, así que `f (T (T x₀)) ≥ f x₀`. Pero el rango
   pide `f (T (T x₀)) < f (T x₀) < f x₀`.

`#print axioms`: sólo los tres estándar. La hipótesis no es vacía: el gráfico de `id` es definible.

## Alcance honesto
- Las funciones definibles en Presburger son exactamente las eventualmente afines por clases de restos. El teorema
  mata toda función de rango "lineal por clases de restos", con cualquier módulo, y no sólo las de radio acotado
  (`Mixed.no_bounded_descent`, ronda 12).
- No mata certificados que usen el producto (como el tamaño `log n` combinado con cifras), ni rangos que bajen recién
  después de varios pasos con cantidad no acotada de pasos. El testigo es la sombra de `−1`, que ya era la barrera
  2-ádica clásica hacia adelante; lo nuevo es la formulación como teorema sobre una clase lógica de certificados.
- Es un teorema de barrera, no un avance hacia la prueba.
- Novedad: el argumento es corto y probablemente folclórico; no lo encontramos formalizado. Lo que no es nuestro:
  Ginsburg–Spanier y su formalización en Mathlib (Dexin Zhang, 2025).
