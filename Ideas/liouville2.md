# Idea: Liouville 2-ádico para palabras de paridad (candidatas g1-t1 + g1-t3, ronda 20)

**Estado:** probado (lema y corolarios en Lean; el corolario sturmiano usa un teorema de la literatura)
**Frente:** divergencia (restricción sobre las palabras de paridad de cualquier órbita)
**Lean:** `Collatz/Liouville2.lean` (namespace `Collatz.Liouville2`), axiomas estándar

## Enunciados

Mapa acelerado `T` (`n/2`, `(3n+1)/2`), `par n i = T^i(n) mod 2`.

1. **`liouville`.** Si las primeras `p·j` paridades de `n` son un bloque de largo `p` (con `k` pasos impares) repetido
   `j ≥ 1` veces, y `T^p(n) ≠ n`, entonces `2^(pj) · 2^k ≤ 2^p · 3^k · (n + 1)`, o sea `2^(p(j−1)) ≤ (3/2)^k (n+1)`.
2. **`no_long_square`.** Si la palabra de `n` empieza con un cuadrado `VV` de período `p` y `T^p(n) ≠ n`, entonces
   `4^p ≤ 3^p (n + 1)`: el período es a lo sumo `log(n+1)/log(4/3) ≈ 2,41 · log₂(n+1)`.
3. **`periodic_of_squares`.** Si la palabra de `n` empieza con cuadrados de período arbitrariamente grande, `n` es un
   punto periódico de `T`.
4. **Corolario (en papel):** ningún entero `n ≥ 0` tiene palabra de paridad **sturmiana**, para ninguna pendiente ni
   intercepto. Toda palabra sturmiana empieza con infinitos cuadrados (Allouche–Davison–Queffélec–Zamboni, J. Number
   Theory 91 (2001); Damanik–Killip–Lenz, CMP 212 (2000); citado en Berthé–Holton–Zamboni, Acta Arith. 122 (2006), §1,
   leído en la copia de HAL) y no es periódica, así que 3 da una contradicción. Lo mismo vale en cada punto de la
   órbita, porque los corrimientos de una palabra sturmiana son sturmianos.

## La prueba (de 1)

Sobre un bloque, `2^p · T^p(m) = 3^k · m + a` con `a` determinado por las paridades (`iter_formula`, `coef`), y
`a · 2^k + 2^p · 2^k ≤ 2^p · 3^k` (`coef_bound`). Con `b = 2^p − 3^k` e `Y = b·m − a`, cada bloque cumple
`2^p · Y' = 3^k · Y`; tras `j` bloques, `2^(pj) ∣ Y₀` por coprimalidad. `Y₀ = 0` equivale a `T^p(n) = n` (el punto
fijo del bloque es el racional `a/b`, el ciclo racional de palabra `V^∞`). Si no, `2^(pj) ≤ |Y₀| ≤ max(2^p, 3^k)·n + a`.
Es el argumento de Liouville (una órbita entera no puede aproximar 2-ádicamente demasiado bien a un racional), sin
salir de ℤ.

## Datos

- **Ajuste de 2:** para `n < 2^18`, el cuadrado inicial más largo llega al 45 % del máximo permitido (`n = 2151`,
  período 12; `scripts/explore/checks/g1/` y el juez de solidez: sin violaciones de 1 para `n < 2^21`, `p ≤ 24`).
- **Sturmianas con intercepto arbitrario, numérico:** para pendientes irracionales en (0,63; 0,9), incluidas algunas con
  cocientes parciales 8, 30 y 40, aparece siempre un cuadrado temprano que excede lo que permite el lema por un margen
  que crece linealmente con el tope de períodos. Consistente con 4; el teorema de la literatura lo hace innecesario.

## Alcance honesto

- Es una restricción sobre **palabras**, no sobre órbitas: excluye una familia de medida cero (las sturmianas, que son
  las palabras "más equilibradas") y, en general, toda palabra que empiece con cuadrados largos. Una palabra al azar no
  tiene cuadrados largos al principio, así que esto no excluye la divergencia genérica.
- El lema 1 es elemental y probablemente folklore (aproximación 2-ádica de puntos periódicos racionales; Lagarias).
  El corolario sturmiano no lo encontramos en la literatura (búsqueda rápida; López–Stoll, arXiv:2101.12747, estudian
  vectores de paridad sturmianos sin probar que no existen).
- Del lado de la divergencia, lo que dice es: una órbita divergente no puede tener una palabra demasiado regular. La
  pregunta que queda abierta es cuánta "irregularidad" (cuadrados, potencias, complejidad) fuerzan los enteros.

## Próximo paso posible

Generalizar 2 de cuadrados a potencias fraccionarias `V^{1+δ}` (ya está en 1 con `j` entero; falta el prefijo parcial)
y cruzar con el exponente crítico inicial `ice(ω)` de Berthé–Holton–Zamboni: toda palabra con `ice(ω) > 1 + log₂(3/2)`
y prefijos largos queda excluida. Eso conecta la pregunta con la combinatoria de palabras.
