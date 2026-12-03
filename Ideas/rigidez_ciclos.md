# Idea: rigidez de las palabras de un ciclo (dirección 1, 2026-12-02)

**Estado:** refutada (como ruta); queda como barrera, con números
**Frente:** ciclos

## Enunciado

Un ciclo de Syracuse con k pasos impares y A mitades tiene exponentes a_0, …, a_{k−1} ≥ 1 (la "palabra") y
elementos x_j = S_j/D, con D = 2^A − 3^k y S_j = Σ_i 3^{k−1−i} 2^{a_j+…+a_{j+i−1}} (la rotación que arranca en j).
Sea x_min(a) = min_j S_j/D, **como número racional** (sin pedir que sea entero).

Pregunta: si sabemos que x_min ≥ V con V grande (todo n < 2⁷¹ llega a 1, así que V = 2⁷¹), y V es comparable con
el máximo posible de x_min para ese (k, A), ¿la palabra queda obligada a parecerse a la palabra de Christoffel
(la más equilibrada, de pendiente A/k)? Si sí, S quedaría casi determinado y "D | S" sería una pregunta sobre un número
explícito, atacable con Baker y fracciones continuas. Si no, es una barrera.

**Respuesta corta: no.** Estar cerca del máximo obliga a que el camino de la palabra pase *la mayor parte del tiempo*
cerca de su cima, pero el resto es libre: el conjunto de palabras con x_min ≥ θ·máx tiene tamaño exponencial en k
para todo θ < 1, y sus palabras típicas están lejos de Christoffel (Hamming ≈ k/2 después de la mejor rotación).
Y en la situación real θ es ≈ 0,75 en el mejor caso y baja rápido.

## Filtro de barreras
- ¿Falla para 5n+1? No aplica: es una pregunta sobre tamaño de racionales, no usa integralidad. Justamente por eso
  no podía cerrar el problema solo (barrera de Dirichlet, `Ideas/anfitrion.md`); la esperanza era que *reduciera*
  la integralidad a un número explícito.
- ¿Usa n > 0? Sí (D > 0 y x_min > 0).
- ¿Va más allá de mod 2^k? Sí, es arquimediana.
- ¿Va más allá de "casi todos"? Es sobre todas las palabras, pero no alcanza.
- ¿Usa algo específico de 3n+1? Sólo log₂3 a través de la pendiente.

## Literatura

**Fernández–Ibáñez, "Christoffel words as extremal structures in Collatz dynamics", arXiv:2607.24844 (jul. 2026).**
Usan el mapa T(x) = (3x+1)/2, x/2, con palabras d de largo N y r unos; en nuestra notación N = A, r = k.
- C(d) = Σ_{i=1}^{N} 2^{i−1} 3^{r_i(d)} d_i (r_i = unos estrictamente a la derecha de i) **es nuestro S**, sin
  normalizar; para un ciclo, x = C(d)/(2^N − 3^r). C_min(d) = mínimo sobre las N rotaciones.
- **Teorema 7.3:** para todo N, r, max_{d ∈ D_{N,r}} C_min(d) = C(Christoffel), **con unicidad salvo rotación.**
  Prueba: la rotación que minimiza se lleva a la de Christoffel con trasposiciones 10 → 01, y cada una aumenta C
  estrictamente (Prop. 5.2).
- Fórmula: C(chr) = Σ_{j=1}^{r} 2^{⌊(j−1)N/r⌋} 3^{r−j}, y la cota C(chr)/(2^N − 3^r) ≤ 1/(2^{N/r} − 3)
  (Teorema 8.2, Corolario 8.3). Consecuencias que sacan: no hay ciclos con N > 2r, y N = 2r sólo el trivial
  (conocido, Lagarias 1985).
- **Sobre palabras casi máximas no dicen nada:** sólo que toda palabra que no es Christoffel es estrictamente peor.
  No hay segundo mejor, ni brecha, ni estabilidad. Los autores sugieren (Discusión, sin teorema) que un ciclo entero
  tendría que venir de un patrón "subóptimo".

Verificamos el Teorema 7.3 por fuerza bruta (exacto, con `Fraction`) en (5,8), (7,12), (8,13), (10,16), y en flotante
(con el máximo rechequeado exacto) en los 8 casos de la tabla de abajo, hasta 21 474 180 palabras.

## Método (`scripts/cycle_word_rigidity.py`)

Fórmula de trabajo (exacta): con el camino G_m = (a_0 + … + a_{m−1}) − m·log₂3,

  x_j = (3^k / (3D)) · Σ_{i<k} 2^{G_{j+i} − G_j}.

O sea, x_j es grande si el camino, mirado desde j, no baja mucho de G_j durante una vuelta. El mínimo lo dan los
puntos más altos, y queda x_min ≈ (1/(3Λ))·Σ_i 2^{−(profundidad de i bajo la cima)}, Λ = ln(2^A/3^k). La palabra de
Christoffel tiene todo el camino a menos de 1 de la cima; por eso gana.

Distancias a Christoffel: δ = max G − min G (discrepancia; Christoffel < 1) y ham = mínimo sobre rotaciones de las
posiciones que difieren de la composición de Christoffel.

Modos: `exhaust` (todas las composiciones), `construct` (familias explícitas), `mcmc` (muestreo uniforme de
{x_min ≥ θ·máx}), `random` (palabras al azar), `real` (k ≈ 7·10¹⁰), `check` (recálculo exacto). Cada uno tarda
menos de 2 minutos.

## Evidencia numérica

### 1. Exhaustivo (todas las composiciones de A en k partes)

| (k, A) | palabras | máx x_min | = FI y Christoffel | 2.º mejor / máx | fracción ≥ 0,9·máx | fracción ≥ 0,5·máx | ham máx (θ = 0,5) |
|---|---|---|---|---|---|---|---|
| (5, 8) | 35 | 24,54 | sí | 0,900 | 0,143 | 1 | 3 |
| (7, 12) | 462 | 2,669 | sí | 0,936 | 0,061 | 0,864 | 5 |
| (10, 16) | 5 005 | 24,54 | sí | 0,949 | 0,0090 | 0,804 | 7 |
| (12, 20) | 75 582 | 4,600 | sí | 0,945 | 4,4·10⁻⁴ | 0,459 | 9 |
| (15, 24) | 817 190 | 24,54 | sí | 0,965 | 3,5·10⁻⁴ | 0,478 | 10 |
| (17, 27) | 5 311 735 | 108,0 | sí | 0,972 | 4,9·10⁻⁴ | 0,474 | 11 |
| (17, 28) | 13 037 895 | 5,589 | sí | 0,978 | 2,3·10⁻⁴ | 0,333 | 12 |
| (18, 29) | 21 474 180 | 13,35 | sí | 0,974 | 1,9·10⁻⁴ | 0,374 | 12 |

(En (17, 28) A no es el mínimo admisible; se incluye como control.)
Con θ ≤ 0,1 **todas** las palabras pasan: para k ≤ 18 todo está dentro de un factor 10 del máximo.
(10,16) y (15,24) repiten el valor de (5,8): su palabra de Christoffel es la de (5,8) repetida.

Lo que se ve: el máximo es Christoffel y es único (salvo rotación), como dice FI; pero **el segundo mejor se acerca
al máximo** (0,90 → 0,974): una sola trasposición cuesta del orden de 1/k. No hay brecha uniforme. Y con θ = 0,5
la distancia máxima a Christoffel ya es ≈ 2k/3 (ham 12 de 18).

### 2. Palabras al azar (`random`, 2 000 composiciones uniformes por caso)

| (k, A) | mediana de x_min/máx | k · mediana | fracción ≥ 0,01 | fracción ≥ 0,001 |
|---|---|---|---|---|
| (41, 65) | 0,284 | 11,6 | 1 | 1 |
| (306, 485) | 0,052 | 16,0 | 1 | 1 |
| (665, 1055) | 0,023 | 15,2 | 0,947 | 1 |
| (15601, 24727) | 1,06·10⁻³ | 16,6 | 0 | 0,544 |
| (79335, 125743) | 2,14·10⁻⁴ | 17,0 | 0 | 0 |

Una palabra al azar tiene x_min/máx ≈ 16/k (el camino al azar pasa O(1) pasos cerca de su cima). Así que para θ fijo
la fracción de palabras con x_min ≥ θ·máx tiende a 0: **la presión de tamaño sí descarta casi todo**. La pregunta es
qué queda.

### 3. Qué queda: familias explícitas (`construct`, verificadas exactas hasta k = 15 601)

(a) Christoffel con un bloque de L = frac·k partes reemplazado por (1, …, 1, 2, …, 2) con la misma suma: el camino
baja ≈ 0,24·L y vuelve. Misma (k, A).

| (k, A) | frac | x_min/máx | δ | ham |
|---|---|---|---|---|
| (306, 485) | 0,5 | 0,523 | 37,4 | 74 |
| (665, 1055) | 0,5 | 0,444 | 81,7 | 160 |
| (15601, 24727) | 0,1 | 0,900 | 379 | 758 |
| (15601, 24727) | 0,5 | 0,500 | 1 894 | 3 788 |
| (79335, 125743) | 0,1 | 0,900 | 1 926 | — |
| (79335, 125743) | 0,5 | 0,500 | 9 631 | — |

x_min/máx ≈ 1 − frac **sin importar la profundidad**: los puntos hondos tienen x_j enorme y no compiten por el mínimo;
lo único que se pierde es la contribución del bloque a la suma de la cima. Con θ = 0,9 la discrepancia puede ser
≈ 0,024·k (379 en k = 15 601).

(b) Lo mismo con un bloque **al azar**: permutación aleatoria de las partes de Christoffel del bloque, rotada dentro
del bloque (lema del ciclo) para que no supere la cima. Peor de 20 muestras: x_min/máx = 0,901 (frac 0,1),
0,501 (frac 0,5), 0,101 (frac 0,9) en k = 15 601; ham medio ≈ k/2 para frac 0,5 en k = 306 y 665.

**Cuenta (argumento, no formalizado):** hay ≈ C(L, 0,415·L)/L ≈ 2^{0,979·L} bloques así, así que

  #{a : x_min(a) ≥ (θ − o(1))·máx} ≥ 2^{0,979·(1−θ)·k − O(log k)},

contra ≈ 2^{1,506·k} palabras en total. Exponencial para todo θ < 1.

### 4. Muestreo uniforme del conjunto (`mcmc`, Metropolis con movidas a_i −= 1, a_j += 1, arranca en Christoffel)

| (k, A) | θ | δ medio | ham / k |
|---|---|---|---|
| (306, 485) | 0,9 | 2,65 | 0,25 |
| (306, 485) | 0,5 | 6,04 | 0,53 |
| (665, 1055) | 0,9 | 3,54 | 0,24 |
| (665, 1055) | 0,5 | 7,31 | 0,54 |
| (665, 1055) | 0,01 | 34,2 | 0,58 |

Con θ = 0,9 la aceptación es 0,1–0,2 % y la cadena seguramente no mezcló: los números son cotas inferiores de lo
lejos que está una palabra típica. Aun así, ham/k ≈ 1/4 con θ = 0,9 y ≈ 1/2 con θ = 0,5, y δ crece con k.

### 5. La situación real (`real`, mpmath con 60 dígitos)

El máximo de x_min es C(chr)/D ≈ k / (6 (ln 2)² ε), con ε = A − k·log₂3 (estimación verificada contra el valor exacto
en k = 41, 306, 15 601; error relativo ≤ 2^ε − 1). La cota de FI, 1/(2^{A/k} − 3) ≈ k/(3 ln 2 · ε), es 1/(2 ln 2) ≈
1,39 veces más grande. Para que haya un ciclo con x_min ≥ 2⁷¹ hace falta máx ≥ 2⁷¹, o sea ε muy chico: sólo los
semiconvergentes por arriba de log₂3 sirven.

| k (semiconvergente por arriba) | ε | máx x_min | θ = 2⁷¹/máx |
|---|---|---|---|
| 6 586 818 670 | 1,46·10⁻¹¹ | 1,56·10²⁰ | 15,1 (imposible) |
| **72 057 431 991** | 7,95·10⁻¹² | 3,14·10²¹ | **0,751** |
| 137 528 045 312 | 1,30·10⁻¹² | 3,68·10²² | 0,064 |
| 890 638 885 193 | 1,12·10⁻¹² | 2,75·10²³ | 0,0086 |
| 5 409 303 924 479 | 9,5·10⁻¹⁴ | 1,97·10²⁵ | 1,2·10⁻⁴ |
| 64 021 008 208 555 | 1,65·10⁻¹⁴ | 1,34·10²⁷ | 1,8·10⁻⁶ |

Chequeo lateral: el primer semiconvergente con máx ≥ 2⁷¹ es exactamente k = 72 057 431 991, la cota condicional de
`Collatz/EliahouBounds.lean` (`cycle_period_ge_of_verified_2_71`). Son el mismo argumento visto de dos lados.

Así que **θ es a lo sumo ≈ 0,75, y sólo en el primer k posible**; para k más grandes θ cae, a grandes rasgos como 1/k²
(en los semiconvergentes máx crece como k² y V = 2⁷¹ está fijo). En los múltiplos m·q de un k admisible el máximo es el mismo (la palabra de Christoffel
es la de q repetida) y el conjunto de palabras crece. Incluso con θ = 0,75 la sección 3 deja ≥ 2^{0,24·k} ≈
2^{1,7·10¹⁰} palabras.

## Formalización

Nada en Lean: el resultado es negativo. Si sirviera para algo, lo formalizable sería el Teorema 7.3 de FI (máximo
único en Christoffel; la prueba por trasposiciones es elemental) y la identidad x_j = (3^k/(3D)) Σ 2^{G_{j+i}−G_j}.

## Por qué falló / qué aprendimos

1. **El máximo es rígido, lo casi máximo no.** FI prueban unicidad del maximizador; pero el segundo mejor está a
   distancia relativa ~1/k y, más en general, x_min/máx mide sólo *qué fracción (pesada) de la vuelta pasa el camino
   cerca de su cima*. Lo que el camino haga en el resto (excursiones hacia abajo, de cualquier forma y profundidad)
   casi no cuesta. Toda "estabilidad" posible es de la forma: x_min ≥ θ·máx ⇒ una fracción ≈ θ de la palabra es
   localmente equilibrada. Eso no determina S.
2. **La presión real es moderada.** θ = 2⁷¹/máx ≤ 0,75, y sólo en k = 72 057 431 991; después baja (a grandes
   rasgos como 1/k², porque en los semiconvergentes ε ~ 1/k y máx ~ k²). Ojo: aun con θ ~ 10⁻⁶ la condición descarta
   casi todas las palabras (una al azar tiene x_min/máx ≈ 16/k ~ 10⁻¹³ ahí), pero lo que sobrevive es exponencial.
3. **Tamaño no ve integralidad.** Aun en el mejor caso, el conjunto que sobrevive tiene ~2^{c·k} palabras con S
   distintos; "D | S" sigue siendo una pregunta sobre una familia exponencial, no sobre un número explícito. Es la
   misma pared que `Ideas/anfitrion.md` (Observación 3): la integralidad tiene que entrar de verdad.

**Barrera registrada:** *la presión de tamaño fija la palabra sólo en promedio (fracción del tiempo cerca de la
cima), nunca puntualmente; el conjunto de palabras con x_min ≥ θ·máx tiene entropía ≥ 0,979·(1−θ) bits por paso
impar.* (heurístico/experimental; la cota de entropía es un argumento corto no formalizado.)

## Qué haría falta para seguir

- Una versión "con integralidad" de la rigidez: no x_min ≥ V sino x_j enteros para todo j, que fuerza congruencias
  entre rotaciones (S_{j+1} = (3S_j + D)/2^{a_j} exacto). Eso ya es el frente "S mod D" de la ronda 15, donde no
  apareció ningún invariante.
- O combinarlo con la estructura de m-ciclos (Simons–de Weger, Hercher): ellos sí acotan el número de bloques
  (cimas locales) con Baker. La sección 3 muestra que las palabras casi máximas pueden tener pocas excursiones
  grandes, así que el número de bloques no está forzado a ser grande por el tamaño; habría que ver si hay una cota
  cruzada (pocas excursiones ⇒ S casi explícito ⇒ Baker). No lo probamos.
