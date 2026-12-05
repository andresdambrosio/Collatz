# 12. Barreras: por qué fallan los métodos locales

> Código y notas: `Collatz/Carries.lean`, `Ideas/LAB.md`, `Ideas/acarreos.md`, `Ideas/dos_bases.md`,
> `Ideas/potenciales_no_locales.md`, `Ideas/induccion_reforzada.md`, `scripts/carry_*.py`, `scripts/two_base_exact.py`

## La idea

Los capítulos anteriores fueron, casi todos, sobre verificar lo que ya se sabía. Este cuenta el **laboratorio**:
diecisiete rondas de intentos propios de acercarse a la prueba, todos fallidos, y lo que aprendimos de por qué fallan.
Una barrera bien entendida le ahorra trabajo al próximo que lo intente.

El protocolo de cada ronda fue siempre el mismo:

1. **Idea completa**: tiene que decir cómo descarta *a la vez* ciclos y divergencia.
2. **Filtros**: ¿falla para $5n+1$? ¿usa que $n > 0$? ¿va más allá de las últimas cifras y de "casi todos"?
3. **Antecedentes**: casi todo ya se intentó, así que hay que buscar antes de invertir.
4. **Un experimento** que pueda refutar la idea.
5. **Lean**, sólo para lo que sobreviva.
6. **Registrar el fracaso** con su causa exacta.

## Rondas 1 a 5: siempre el mismo lugar

Probamos subir el "casi todos" de Tao a "todos" con el árbol de predecesores, funciones potenciales calculadas por
autómatas, la conjugación 2-ádica, ciclos con el método de picos, rigidez y equidistribución, el catálogo de 29
paradigmas de Chang (2026) y el problema de juguete de Erdős sobre las cifras ternarias de $2^n$. Todas las vías
terminan en el mismo punto: **probar algo sobre la estadística de UNA órbita concreta**. Las herramientas fuertes
que existen (dígitos en dos bases, dinámica $\times 2 \times 3$, sumas exponenciales) son **distribucionales**:
hablan de proporciones, y a Collatz le falta siempre un enunciado **puntual**.

## Ronda 6: la escalera de acarreos

**[Literatura]** En los polinomios con coeficientes en $\mathbb{F}_2 = \{0, 1\}$, donde $1 + 1 = 0$, el análogo de
Collatz **está demostrado** (Hicks, Mullen, Yucas y Zavislak, 2008). Leído en binario, ese mapa es $3n+1$ **sin
acarreos**: se suma `n + 2n + 1` olvidando todos los "me llevo uno". Sin acarreos el número nunca se alarga, y con
finitas cifras posibles no hay divergencia.

Construimos una escalera entre los dos mundos: en $C_k$ cada acarreo tiene una edad y muere si recorre más de $k$
columnas. $C_0$ son los polinomios (resuelto) y $C_\infty$ es Collatz.

- **[Lean]** Con *cualquier* regla de acarreo, el paso es inyectivo sobre las últimas $m$ cifras
  (`out_injective_below`). Mirados desde abajo, $C_0$, $C_2$ y Collatz son el mismo sistema: una biyección de los
  enteros 2-ádicos que mezcla las cifras como una moneda. Lo que los distingue es sólo el **tamaño**.
- **[Experimento]** Ya en $k = 2$ aparecen excursiones largas, ciclos falsos (como $3 \to 5 \to 6 \to 3$) y la
  estadística de Collatz. **La dificultad aparece completa con acarreos de largo 2.**
- **[Experimento]** No hay potencial local (largo + pesos de ventanas de cifras) para $C_2$ ni para Collatz. Los
  testigos son números **ralos**, con bloques de unos separados por muchos ceros: cada bloque evoluciona por su
  cuenta, y ningún término local puede "saber" que más adelante la paridad compensa. Es la **barrera de
  localidad**.
- **[Experimento]** Tampoco hay certificados árticos de "largo acotado" chicos: con SAT, UNSAT hasta matrices
  $4 \times 4$ (y parcialmente $5 \times 5$). El potencial verdadero necesita una cantidad de estados que crece
  exponencialmente con las cifras leídas.

## Rondas 7 y 8: análisis complejo y la barrera de signo

La ronda 7 fue Berg–Meinardus (capítulo 11): el análisis complejo dice "el grafo es conexo" en otro idioma. La
ronda 8 leyó los papers de rStation, que ya habían llegado a lo mismo que nosotros por otro lado y lo habían
probado como teorema. Los certificados de tamaño fijo mueren en los **ciclos negativos** $-1$, $-5$, $-17$ y en sus
sombras, que se acumulan a toda profundidad 2-ádica: es la **barrera de signo**. Ningún método de estados finitos
distingue a los positivos de esos puntos periódicos negativos.

## Ronda 10: dos bases a la vez

Collatz es una pelea entre dos bases: multiplicar por 3 es fácil en base 3 y dividir por 2 es fácil en base 2.
¿Una potencial que lea las dos escrituras a la vez? **[Experimento]** Con un test exacto sobre autómatas
(`scripts/two_base_exact.py`), la mejor potencial posible es la más tonta, el largo en bits, y las ventanas en una
o dos bases no mejoran **nada**. La razón: $-1$ es un punto fijo que se escribe `…1111` en binario y `…2222` en
ternario, y los números $6^K m - 1$ se ven quietos en las dos bases mientras crecen.

## Ronda 11: cuatro ideas raras

- **Potenciales no locales.** La única potencial que funciona es "cuánto va a crecer la órbita en el futuro", y que
  eso sea finito para todo $n$ **es** que no haya divergencia. La potencial buscada es media conjetura.
- **Dinámica holomorfa.** Al extender Collatz a una función entera del plano complejo, las derivadas en los enteros
  son datos libres: la teoría devuelve lo que uno le pone y no distingue $3x+1$ de $5x+1$.
- **Inducción reforzada.** Reglas finitas que dejan bajar a $n$ por cualquier camino del grafo, hacia adelante o
  hacia atrás, mejoran pero se estancan. Hay puntos **mixtos**, como el que vale $-1$ en $\mathbb{Z}_2$ y $0$ en
  $\mathbb{Z}_3$: hacia adelante imitan a $-1$, y hacia atrás no tienen predecesores.
- **La familia $3x + a$.** Promediar sobre todos los $a$ diluye el caso $a = 1$: otra vez "en promedio" contra
  "en este caso".

## Ronda 12: el punto mixto, probado

La ronda 11 dejó una conjetura chica, C1. La ronda 12 la probó, y la versión entera está en Lean:

```lean
theorem Mixed.ball_ge (h2 : 2 ^ (R + 1) ∣ n + 1) (h3 : 3 ^ (R + 1) ∣ n)
    (hz : Ball n k z) (hk : k ≤ R) : n ≤ z

theorem Mixed.no_bounded_descent (R : ℕ) :
    ¬ ∀ n, 2 ≤ n → ∃ k z, k ≤ R ∧ Ball n k z ∧ z < n
```

`Ball n k z` dice que hay un camino de $k$ pasos de $n$ a $z$ en el grafo **no dirigido** de Collatz: se puede ir
hacia adelante ($z \mapsto T(z)$) y hacia atrás ($z \mapsto 2z$, y $z \mapsto (z-1)/3$ si $z \equiv 4 \pmod 6$).
**[Verificado en Lean]** Si $n$ termina en $R+1$ unos en binario y en $R+1$ ceros en ternario, nada a distancia
$\le R$ de $n$ es menor que $n$. Así que ninguna regla de descenso con radio fijo funciona, ni siquiera dejando ir
hacia atrás. Una regla finita (clases de restos más caminos de largo acotado) siempre tiene radio fijo.

La idea de la prueba: un camino de $n$ a $z$ es una función afín $g$, con $z = g(n)$. Seguimos el par
$u = g(-1)$, $b = g(0)$. El $u$ decide las paridades (porque $n$ está 2-ádicamente cerca de $-1$) y el $b$ decide
los restos módulo 3 (porque $n$ está 3-ádicamente cerca de $0$). El invariante es: $u \le -1$ y
$b + 1 \ge (3/2)^e$ si el denominador de $b$ es $2^e$. Ese invariante solo no se conserva. Lo que se conserva es
"toda la órbita hacia adelante lo cumple". Al final, $z = (b - u)\,n + b \ge n$.

**Lo que dice y lo que no.** La versión hacia adelante es clásica: $2^K - 1$ sube durante $K$ pasos. Que tampoco
alcance ir hacia atrás no lo encontramos en la literatura (búsqueda corta: hay preprints con la barrera 2-ádica hacia
adelante, no con la mixta). No es un avance hacia la conjetura. Es una barrera: cualquier prueba tiene que usar
caminos de largo no acotado, es decir, el tamaño de la órbita entera.

## Ronda 13: el juguete $C_3$ por dentro

¿Será más fácil la escalera de acarreos? En $C_3$ los acarreos mueren a las 3 columnas, así que las cifras de arriba sólo
dependen de las cifras de arriba.

- **[Experimento]** El máximo crecimiento de la cabeza en $t$ pasos impares es exactamente $\lceil 3t/2 \rceil$
  (calculado con transductores para $t \le 9$; en $\mathbb{Z}$ es $\lceil t\log_2 3 \rceil$). Como es mayor que $t$,
  la cabeza sola no frena a la órbita. Sólo sale que una órbita divergente necesitaría al menos $2/3$ de pasos impares.
- **[Experimento]** Ninguna órbita de $C_3$ con hasta 26 cifras vive más de ~$3{,}4\,L$ pasos; en Collatz la razón
  llega a 22,7. El mecanismo es el **colapso de la cabeza**: una tira de unos arriba hace morir el acarreo y el número
  pierde varias cifras de golpe.
- **Lectura.** Probar que $C_3$ no diverge exige acoplar la cabeza con las paridades de abajo, la misma pared. Y el
  colapso de la cabeza no existe en $\mathbb{Z}$.

## Ronda 14: el truco de Flatto–Lagarias–Pollington

Su teorema sobre el mapa $\times 3/2$ de Mahler vale para **toda** órbita. **[Literatura]** La fuerza viene de
combinatoria de palabras (Morse–Hedlund) más la hipótesis de que las partes fraccionarias caen en una ventana chica.
**[Experimento]** En Collatz el levantamiento existe: una órbita divergente cumple $n_k + t_k = \xi M_k$ exacto, y la
corrección $t_k$ evoluciona por el mapa $3x-1$. Pero no hay ventana que violar, así que no sale nada.

## Ronda 15: el anfitrión del contraejemplo

Catalogamos lo que cumpliría un contraejemplo y buscamos pares de propiedades que choquen. **[Experimento]** Las
propiedades sobre la palabra de paridades nunca chocan (en ℤ₂ toda palabra es posible). De las 25 clases forzadas en
Lean, 6 sólo usan el signo y 19 usan que el número es entero: las evita algún ciclo de $3x+d$. Para ciclos, $S$ módulo
los primos de $2^A - 3^k$ se reparte uniforme: no hay obstrucción local a que $2^A - 3^k$ divida a $S$.

## Ronda 16: cuatro frentes a la vez

**[Experimento]** Cerca del máximo, las palabras de un ciclo no son rígidas: el tamaño no fija $S$. Antihydra quedó como
banco de prueba para herramientas "de una órbita". Un filtro automático con todos los contraejemplos del laboratorio
descartó 45 de 47 ideas. **[Lean]** Steiner: no hay 1-ciclos, condicional a una cota de Rhin.

## Ronda 17: los tramos paradójicos

Un tramo de $k$ pasos con $j$ impares es **paradójico** si $3^j < 2^k$ pero la órbita termina más arriba
(Rozier–Terracol). **[Lean]** En un tramo así algún impar es chico: como
$T^k(n)/n = (3^j/2^k)\prod(1 + 1/(3y_i))$, si todos los $y_i$ fueran grandes el producto no alcanzaría
(`Paradoxical.exists_small_of_paradoxical`). **[Experimento]** Con esa cota, una búsqueda hasta $1{,}4\cdot 10^9$
muestra que todo tramo paradójico con a lo sumo 970 impares es uno de los 593 conocidos, y 588 de ellos pasan por la
órbita de 27. Que haya finitos implicaría que no hay ciclos, así que es al menos igual de difícil.

## Ronda 18: Presburger y los marcadores de fin

> Código: `Collatz/Presburger.lean`. Nota: `Ideas/presburger.md`, `Ideas/certificados_marcadores.md`.

**La barrera de Presburger.** Una prueba de terminación clásica es una **función de rango**: una $f : \mathbb{N} \to
\mathbb{N}$ con $f(T(n)) < f(n)$ para todo $n \ge N$. Si Collatz es cierta, existe (el tiempo de parada sirve).
**[Lean]** Ninguna puede ser definible en la **aritmética de Presburger** (números naturales con $0$, $1$, $+$ e
igualdad, sin producto), aunque se le permitan parámetros (`PresburgerBarrier.no_presburger_ranking`).

La prueba tiene tres pasos:

1. **[Literatura, en Mathlib]** Ginsburg y Spanier (1966): un conjunto definible en Presburger es *semilineal*, una
   unión finita de conjuntos de la forma $a + \mathbb{N} v_1 + \dots + \mathbb{N} v_r$.
2. Si el conjunto es el gráfico de una función, cada pieza tiene a lo sumo un generador: con dos, se encuentran dos
   puntos distintos con la misma abscisa. Así que cada pieza es un punto o un **rayo** $a + k v$, y sobre un rayo $f$
   crece con $k$.
3. El testigo es la sombra de $-1$ otra vez. Si $P$ es múltiplo de todos los pasos de los rayos y $x_0 = 2PM - 1$,
   entonces $T(x_0) = 3x_0 + 1$ y $T(T(x_0)) = x_0 + PM$: dos pasos después estamos en el mismo rayo, más arriba, así
   que $f$ no bajó.

Cubre toda función de rango "lineal por clases de restos", con cualquier módulo. Es la versión fuerte de la pregunta
que había dejado abierta la ronda 12. No cubre certificados que usen productos, como $\log n$.

**Los marcadores de fin.** La última idea que había pasado el filtro de la ronda 16 eran pesos que leen el número
**entero**, con las dos puntas marcadas, como los decisores que se usaron para el Busy Beaver. **[Experimento]** Antes
de buscarlos para Collatz los probamos en un caso resuelto, los polinomios sobre $\mathbb{F}_2$, donde
$n \mapsto n \oplus 2n \oplus 1$ (sin acarreos) siempre llega a 1. Ni ahí aparece un certificado. La razón es la
barrera de localidad: $2^d + 1$ tiene sólo dos unos y tarda $2d + 1$ pasos en achicarse, y un peso leído por
pedacitos no tiene de dónde sacar $d$ unidades para ir gastando. Además, el tiempo de parada de ese caso fácil no
lo calcula ningún autómata con pesos de tamaño fijo: el rango de su matriz de Hankel crece sin parar. La idea quedó cerrada.

## La síntesis

> En todas las traducciones que probamos (2-ádica, polinomial, acarreos, analítica, reescritura, dos bases), el
> problema o se ve igual o se vuelve trivial. Lo que **nunca viaja** de un idioma a otro es la interacción entre el
> **tamaño real** del número (cuántas cifras tiene, si es positivo) y su **estructura de últimas cifras**.

Los métodos ven datos locales (restos, cifras, derivadas) o promedios, y en esos datos los ciclos negativos y sus
sombras son indistinguibles de los positivos. Lo que separa a los positivos es su **tamaño a lo largo de toda la
órbita**, y ninguna herramienta conocida lo captura.

## Qué es nuestro y qué no

La escalera $C_k$ y los tests exactos en dos bases no los encontramos en la literatura (búsqueda no exhaustiva).
Las barreras de signo y de ventanas están probadas en rStation (collatz_3, 32, 40, 66, 98, 208), y la nuestra de
localidad es parecida. Todo lo de este capítulo es **[Experimento]** salvo `out_injective_below`, la barrera del punto mixto
(`Mixed.no_bounded_descent`) y la de Presburger (`PresburgerBarrier.no_presburger_ranking`), que son teoremas en Lean.
La barrera de Presburger es corta y probablemente folclórica, pero no la encontramos escrita ni formalizada; el
teorema de Ginsburg–Spanier y su formalización en Mathlib no son nuestros.

## Ejercicios

1. (Papel) Calculá $5 \mapsto ?$ en $C_2$ y verificá el ciclo falso $3 \to 5 \to 6 \to 3$.
2. (Papel) Mostrá que $n = 6^K m - 1$ termina en $K$ unos en binario y en $K$ doses en ternario.
3. (Papel) Verificá que con $x_0 = 2PM - 1$ vale $T(T(x_0)) = x_0 + PM$.
4. (Para pensar) Elegí una idea tuya para probar Collatz y pasala por los filtros: ¿funcionaría para $5n+1$? ¿Y para
   el ciclo de $-5$?
