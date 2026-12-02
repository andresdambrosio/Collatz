# Ronda 15: el "anfitrión" del contraejemplo (2026-12-02)

**Origen.** Lección del anuncio de RH con IA (noviembre de 2026, según el relato que circuló: no lo verificamos):
suponer un contraejemplo y obtener dos estimaciones incompatibles sobre un mismo objeto, recombinando técnicas
existentes en un "anfitrión". El laboratorio venía haciendo lo contrario (un método contra el problema entero).
Plan: catalogar todo lo que se sabe de un contraejemplo mínimo y buscar **pares** de propiedades que choquen.

## Catálogo (P = probado en Lean, L = literatura, E = experimento)

Cada propiedad lleva su **ingrediente**: palabra (sólo la sucesión de paridades, o sea 2-ádico), signo, tamaño
(arquimediano) o integralidad (que sea entero y no racional de denominador impar).

### Ciclo no trivial (k pasos impares, A totales, elementos x₁ < … )
| propiedad | estado | ingrediente |
|---|---|---|
| k ≥ 15 601 (`cycle_period_ge_15601`, también sin tabla: `syracuse_cycle_length_ge_15601_farey`) | P | tamaño (todo n < 81 788 928 desciende) |
| k ≥ 72 057 431 991 si todo n < 2⁷¹ llega a 1 (`cycle_period_ge_of_verified_2_71`) | P condicional | tamaño |
| A/k ∈ (log₂3, log₂(3 + 1/x_min)] (sándwich) | P | tamaño |
| x_min ≥ 2⁷¹ | L (Barina 2025, cómputo) | tamaño |
| ≥ 92 mínimos locales (m-ciclos, Hercher 2023) | L | tamaño + Baker |
| x_min = S/(2^A − 3^k) entero | P (ecuación del ciclo, Forge) | **integralidad** |
| visita cada clase forzada (`Forced/Certs.lean`, 25 clases) | P | según la clase (abajo) |
| no hay nada más chico a distancia ≤ R… sólo si x ≡ −1 (2^{R+1}), 0 (3^{R+1}) | P (`Mixed.ball_ge`) | palabra + 3-ádico |

### Órbita divergente (paridades ε, multiplicador Mₖ = ∏ 3^{εⱼ}/2)
| propiedad | estado | ingrediente |
|---|---|---|
| densidad superior de impares ≥ log₃2 | L (clásico) | tamaño |
| paridades no ultimadamente periódicas (si no, punto racional periódico) | L | integralidad débil |
| visita infinitas veces cada clase forzada | P | según la clase |
| levantamiento exacto nₖ + tₖ = ξ·Mₖ, tₖ por el mapa 3x−1 | E (`Ideas/flp_mahler.md`) | tamaño |
| Morse–Hedlund: para todo largo, aU y bU aparecen | L | palabra |
| ningún radio fijo de descenso alcanza en todo el camino | P (`Mixed.no_bounded_descent`) | palabra + 3-ádico |

## Observación 1: las propiedades de palabra nunca chocan entre sí

El 3x+1 2-ádico es conjugado al shift completo (Bernstein–Lagarias): toda sucesión infinita de paridades es la de un
único entero 2-ádico. Así que cualquier conjunto de condiciones sobre la palabra que sea consistente **como
palabras** lo cumple algún punto de ℤ₂. Un choque tiene que involucrar el **signo**, el **tamaño** o la
**integralidad**.

## Observación 2: qué clases forzadas usan la integralidad (experimento)

`scripts/host_rational_cycles.py`: los ciclos enteros primitivos de m ↦ m/2, 3m + d (d impar, 3 ∤ d) son los ciclos
racionales positivos de 3x+1 (x = m/d). Con d < 200 hay 173 (sin contar el trivial). Para cada clase forzada A de
`Forced/Certs.lean` miramos si algún ciclo la evita (residuos de m·d⁻¹ mod 2^k):

- **Ningún ciclo racional positivo evita**: {0}, {1}, {2} mod 4, {2}, {4}, {1,5} mod 8. Pero el ciclo de −1 evita
  {0}, {1} mod 4, {2}, {3}, {4}, {1,5} mod 8, {6}, {12} mod 16 y {27,28} mod 32: esas clases usan el **signo**.
- **Algún ciclo racional positivo evita** las otras 19, por ejemplo {3} mod 4 (el ciclo 1/5 → 8/5 → 4/5 → 2/5,
  d = 5), {1,7} mod 8 (12 a 14 ciclos), {9,15}, {11,15} mod 16, las diez de mod 32 y Bc13 (47 ciclos). Esos teoremas
  usan la **integralidad**: en el certificado entra por los "pins" (que ningún pin sea entero positivo salvo 1, 2, 4).
  Los ciclos de −5 y −17 no evitan ninguna.

## Observación 3: dónde entra cada ingrediente

- **Ciclos.** El separador entre 3x+1 y los 3x+d con ciclos (d = 5, 7, 11, …) es exactamente la integralidad, d = 1.
  Y la barrera de Dirichlet dice que el tamaño solo no alcanza. Así que **toda prueba de "no hay ciclos" tiene que usar
  que x_min = S/(2^A − 3^k) es entero**, y no sólo para k acotado. Es la dirección que la búsqueda bibliográfica puso
  primera en el frente de ciclos (estructura de S mod (2^A − 3^k)).
- **Divergencia.** Ninguna propiedad del catálogo usa la integralidad salvo a través de ciclos (pins). Una órbita
  divergente de 3x+d, reescalada, es una órbita racional positiva divergente de 3x+1 con las mismas propiedades de
  palabra y tamaño. Así que **un argumento de no divergencia armado con este catálogo probaría la no divergencia de
  3x+d para todo d**. No es una contradicción (se conjetura que ningún 3x+d diverge), pero dice que para divergencia la
  integralidad no ayuda: la pelea es sólo tamaño contra palabra. Y rStation (collatz_32, Corolario C) prueba que en la
  versión de certificados de deriva refinar la resolución nunca alcanza (barrera de signo).

## Pares candidatos y estado

| par | chocan? |
|---|---|
| dos propiedades de palabra cualesquiera | no (Observación 1) |
| clase forzada + densidad ≥ log₃2 (divergencia) | es el método de certificados de deriva; tope probado por rStation (Corolario C) |
| levantamiento ξ + Morse–Hedlund | no: la identidad vale para toda palabra, no hay ventana (`Ideas/flp_mahler.md`) |
| integralidad de S/(2^A − 3^k) + palabras con k grande | **abierto**: el único par que la barrera de Dirichlet no descarta |

## Experimento: S mod p (`scripts/host_S_mod_D.py`)

Todas las composiciones de A en k partes, para (k, A) = (5, 8), (7, 12), (8, 13), (10, 16), (12, 20), (13, 21), (15, 24)
(hasta 817 190 palabras), y cada primo p | D = 2^A − 3^k:
- Ninguna palabra da D | S (esperable: el número esperado es N/D, diminuto; no prueba nada).
- S mod p es casi uniforme: frecuencias relativas 0,94–1,06 para p chico (p = 5 con k = 12 tiene un sesgo
  estadísticamente visible pero chico, χ²/(p−1) ≈ 25 con N = 75 582).
- El residuo 0 **no** está deprimido: para p grande (499, 1753) está sobrerrepresentado ×3,5. Explicación: si p | D,
  las palabras con S ≡ 0 (mod p) son los ciclos enteros de 3x + D/p, y cada ciclo aparece k veces (una por rotación).
  Los ciclos de 3x+d llenan el residuo 0 en vez de vaciarlo.
- Conclusión: no hay un invariante de residuos módulo un primo de D que se oponga a D | S. Es lo que predice la
  heurística de Littlewood–Offord de Tao (2011): S mod D se equidistribuye, pero eso no dice nada de evitar el 0.

## Estado: cerrada

El catálogo no tiene pares que choquen. Las propiedades de palabra son compatibles por la conjugación 2-ádica; para
divergencia la integralidad no entra (todo vale igual para 3x+d); para ciclos, el único par vivo (integralidad de
S/D contra palabras) no muestra ningún invariante local. Lo nuevo y útil: la clasificación de las 25 clases forzadas
de Lean por ingrediente (6 usan el signo, 19 la integralidad) y el criterio "un argumento de no divergencia sin
integralidad prueba lo mismo para todo 3x+d".

## Próximo paso posible (no hecho)

Estudiar S mod (2^A − 3^k) para k chico (k ≤ 25): para cada palabra de paridades periódica admisible (A/k en el
intervalo del sándwich, visita las clases forzadas), ¿cómo se distribuye S mod D? ¿Hay un invariante de residuos módulo
algún primo p | D que distinga las palabras que dan ciclos enteros de 3x+d con d chico? Si S mod D se comporta como
uniforme, el par también es compatible y la ronda cierra.
