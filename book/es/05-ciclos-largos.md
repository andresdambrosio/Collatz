# 5. Los ciclos tienen que ser larguísimos

> Código: `Collatz/CycleBound.lean`, `Collatz/CycleBound/` (generado por `scripts/gen_cycle_blocks.py`),
> `Collatz/Bridge.lean`, `Collatz/Forge/Invariants/`

## La idea

¿Puede haber un ciclo distinto de $1 \to 4 \to 2 \to 1$? Nadie lo sabe. Pero se puede probar que, si existe, es
**enorme**: tiene que dar muchísimas vueltas antes de cerrarse. La razón es una cuenta de una línea y un poco de
teoría de números: un ciclo es una aproximación racional *demasiado buena* de $\log_2 3$.

## La matemática

### La ecuación de un ciclo

Usemos el mapa de Syracuse: un impar $n$ va a $(3n+1)/2^{a}$, con $a \ge 1$ la cantidad de veces que hay que
dividir por 2 para volver a un impar. Supongamos un ciclo que visita los impares $n_1, \dots, n_k$ (con
$n_{k+1} = n_1$), dividiendo por 2 un total de $A = a_1 + \cdots + a_k$ veces:

$$n_{i+1} = \frac{3 n_i + 1}{2^{a_i}}, \qquad\text{o sea}\qquad 2^{a_i} n_{i+1} = 3 n_i + 1.$$

Multiplicando las $k$ igualdades, el producto de los $n_{i+1}$ a la izquierda es el mismo que el de los $n_i$
(es el mismo ciclo, corrido), y se cancela:

$$2^A = \prod_{i=1}^{k} \frac{3 n_i + 1}{n_i} = \prod_{i=1}^{k} \left(3 + \frac{1}{n_i}\right).$$

Cada factor es mayor que 3. Si además todos los números del ciclo son al menos $M$, cada factor es a lo sumo
$3 + 1/M$. Entonces

$$3^k < 2^A \le \left(3 + \frac{1}{M}\right)^k,$$

y tomando logaritmos en base 2 y dividiendo por $k$:

$$0 \;<\; \frac{A}{k} - \log_2 3 \;\le\; \log_2\!\left(1 + \frac{1}{3M}\right) \approx \frac{1}{3M \ln 2}.$$

En palabras: $A/k$ es una aproximación de $\log_2 3 = 1{,}58496\ldots$ por arriba, con error menor que algo del
orden de $1/M$. Cuanto más grande es $M$, mejor tiene que ser la aproximación.

### Fracciones continuas

Las mejores aproximaciones racionales de un número las da su **fracción continua**. Para $\log_2 3$, los
convergentes son

$$\frac11,\ \frac21,\ \frac32,\ \frac85,\ \frac{19}{12},\ \frac{65}{41},\ \frac{84}{53},\ \frac{485}{306},\
\frac{1054}{665},\ \frac{24727}{15601},\ \frac{50508}{31867},\ \dots$$

Un teorema clásico dice que una fracción $A/k$ que aproxima mejor que todos los convergentes con denominador
menor tiene que tener denominador grande. Concretamente: si todo número del ciclo es al menos
$M = 81\,788\,928$, la desigualdad de arriba **no tiene solución con $k < 15\,601$**. La primera solución es
justamente el convergente $24727/15601$.

**[Experimento]** Es fácil comprobarlo por computadora: para cada $k$, el único candidato es
$A = \lceil k \log_2 3 \rceil$, y basta ver que $A/k - \log_2 3$ es demasiado grande para todo $k < 15\,601$.
**[Lean]** En el proyecto no lo comprobamos así: está demostrado en el kernel, con aritmética exacta de enteros
(sin logaritmos), en la forma $3^k < 2^A$ y $2^A M^k \le (3M+1)^k$.

### ¿De dónde sale $M$?

La forma clásica de obtener $M$: verificar por computadora que todo número menor que $M$ llega a 1. Así, ningún
número del ciclo puede ser menor que $M$, porque llegaría a 1 y no estaría en un ciclo no trivial.

Pero "llegar a 1" es más de lo necesario. Mirá el **menor** número de un ciclo: por definición, su órbita nunca
baja de él. Entonces alcanza con verificar que todo impar $1 < n < M$ en algún momento **baja de sí mismo**. Es la
misma idea del capítulo 3, ahora usada para ciclos.

**Lema.** Si todo impar $1 < n < M$ tiene un iterado de Syracuse menor que $n$, todo elemento de un ciclo no
trivial es al menos $M$.

*Demostración.* Sea $m$ el mínimo del ciclo. Si $m < M$, tiene un iterado menor que él, que también está en el
ciclo. Contradicción con que es el mínimo. Así que $m \ge M$, y todos los demás también. $\blacksquare$

Y bajar es mucho más barato de verificar que llegar a 1, gracias al truco de Terras (capítulo 3): para la mayoría
de las clases módulo $2^{20}$, los primeros pasos son iguales para todos los números de la clase y se puede probar
**simbólicamente**, para toda la clase a la vez, que bajan.

| Paso | Cantidad |
|---|---|
| Clases impares módulo $2^{20}$ | 524 288 |
| Clases que bajan simbólicamente | 496 959 (94,8 %) |
| Números restantes menores que $M = 78 \cdot 2^{20} = 81\,788\,928$, chequeados uno por uno | 2 131 661 |
| Espera más larga antes de bajar | 376 pasos |

## En Lean

La hipótesis "todo impar chico baja":

```lean
/-- Todo impar `1 < n < M` tiene un iterado de Syracuse menor que él. -/
def DescendsBelow (M : ℕ) : Prop :=
  ∀ n, n % 2 = 1 → 1 < n → n < M → ∃ i, syracuse^[i] n < n
```

El lema del mínimo:

```lean
/-- Bajo `DescendsBelow M`, un elemento de un ciclo no trivial de Syracuse es `≥ M`. -/
theorem syracuse_cycle_ge_of_descends {M n k : ℕ} (hD : DescendsBelow M) (hn : n % 2 = 1)
    (hk : 0 < k) (h : syracuse^[k] n = n) (hne : n ≠ 1) : M ≤ n
```

La prueba toma el mínimo del conjunto finito $\{T^i(n) : i < k\}$ con `Finset.min'` y sigue el argumento de papel.

La ecuación del ciclo en forma entera ("sándwich"):

```lean
theorem cycle_sandwich_of_descends {M n k : ℕ} (hD : DescendsBelow M) (hn : n % 2 = 1)
    (hk : 0 < k) (h : syracuse^[k] n = n) (hne : n ≠ 1) :
    3 ^ k < 2 ^ sExpSum n k ∧ 2 ^ sExpSum n k * M ^ k ≤ (3 * M + 1) ^ k
```

`sExpSum n k` es $A$, la cantidad total de divisiones por 2 en $k$ pasos.

### El descenso simbólico de Terras

```lean
def symDesc (K₀ r : ℕ) : ℕ → ℕ → ℕ → Bool
  ...
  | K, c, fuel + 1 =>
    if K < K₀ ∧ c < r then true
    else if K % 2 = 1 then false
    else if c % 2 = 0 then symDesc K₀ r (K / 2) (c / 2) fuel
    else symDesc K₀ r (3 * K / 2) ((3 * c + 1) / 2) fuel

theorem symDesc_sound {K₀ r : ℕ} : ∀ {K c fuel : ℕ}, symDesc K₀ r K c fuel = true →
    ∀ q, ∃ s, T^[s] (K * q + c) < K₀ * q + r
```

La idea: representamos *todos* los números $n = K q + c$ de la clase a la vez, con $q$ libre. Mientras $K$ sea par,
la paridad de $Kq + c$ es la de $c$ y no depende de $q$, así que podemos dar un paso para toda la clase:
`T_lin_even` y `T_lin_odd` prueban que el resultado vuelve a tener la forma $K' q + c'$. Si en algún momento
$K' < K_0$ y $c' < r$, entonces $K' q + c' < K_0 q + r$ para todo $q$: **toda la clase bajó**. `symDesc_sound` es
el teorema de corrección del programa, el mismo patrón del capítulo 3.

### El teorema

```lean
/-- **Todo ciclo no trivial de `T` tiene período al menos 15601.** Incondicional. -/
theorem cycle_period_ge_15601 {n p : ℕ} (hn : n ≥ 1) (hp : p ≥ 1) (h : iter p n = n)
    (hnt : ¬ InTrivialCycle n) : 15601 ≤ p
```

Está enunciado con las definiciones de la raíz (el `iter` y el `InTrivialCycle` de los capítulos 3 y 4), así que se
puede leer sin saber nada de Syracuse. El puente `cycle_period_ge_of` (en `Bridge.lean`) traduce la cota para
Syracuse (pasos impares) a una cota para el período de $T$, que es todavía mayor.

**[Lean, con `native_decide`]** Verificando que todo impar $1 < n < 2^{32}$ baja (criba mod $2^{20}$ y unos
$1{,}1 \cdot 10^8$ números chequeados uno por uno), la misma cuenta da `cycle_period_ge_79335`: **al menos 79 335 pasos
impares**. El chequeo lo hace código compilado (`native_decide`), no el kernel, así que el teorema depende de un axioma
más: confía en el compilador. Con $2^{34}$ (unas 4 horas de cómputo) sube a **190 537**
(`cycle_period_ge_190537`), con la misma salvedad. Por eso la cota "de kernel" sigue siendo 15 601.

### Sin tabla: el lema de la mediante

> Código: `Collatz/Eliahou.lean`, `Collatz/EliahouBounds.lean`, `scripts/eliahou_cert.py`.

La tabla que descarta $k = 1, \dots, 15\,600$ uno por uno se puede reemplazar por cuatro números. Dos fracciones
$p/q < P/Q$ son **vecinas de Farey** si $qP - pQ = 1$. Entonces toda fracción $A/k$ estrictamente entre ellas tiene
$k \ge q + Q$, porque

$$k = k(qP - pQ) = q\,(kP - AQ) + Q\,(Aq - kp) \ge q + Q,$$

ya que los dos paréntesis son enteros positivos. El sándwich dice que $A/k$ está en $(\log_2 3, \log_2(3 + 1/M)]$. Si
encontramos vecinas de Farey a los dos lados de ese intervalo, listo. Para $M = 81\,788\,928$ son $1054/665$ y
$23673/14936$, y $665 + 14936 = 15\,601$.

```lean
theorem farey_mediant {p q P Q A k : ℕ} (hdet : q * P = p * Q + 1) (h1 : k * p < A * q)
    (h2 : A * Q < k * P) : q + Q ≤ k
```

**[Lean]** Las dos desigualdades con logaritmos se prueban con cotas de $\log 2$ y $\log 3$ certificadas a
$10^{-26}$ por la serie de $\log(1 - x)$ en $x = 1/4$ y $x = 1/9$. Así cualquier $M$ nuevo es un certificado de cuatro
números. Con la verificación hasta $2^{71}$ de Barina (2025) **como hipótesis explícita**, sale que todo ciclo tiene al
menos 72 057 431 991 pasos impares (`cycle_period_ge_of_verified_2_71`).

### Steiner: no hay ciclos de una sola subida

> Código: `Collatz/Steiner.lean`.

Un **1-ciclo** sube $k$ veces seguidas (pasos impares) y después baja $l$ veces seguidas. Steiner (1977) probó que el
único es el trivial. La cuenta lleva a la ecuación de Davison $(2^{k+l} - 3^k)\,h = 2^l - 1$, que obliga a
$3^k < 2^{k+l} < 3^k + 2^l$: una aproximación demasiado buena de $\log_2 3$. **[Lean]** Con una cota de Rhin (1987)
para $|u_1 \log 2 - u_2 \log 3|$ como **hipótesis explícita** sale $k \le 240$, y un chequeo finito en el kernel cierra
el resto (`Steiner.no_one_cycle`). Para $k \le 240$ es incondicional.

### Dos subidas: tampoco (Simons, con una prueba nuestra)

> Código: `Collatz/TwoCycle.lean`.

**[Lean, condicional a Rhin]** `TwoCycle.no_two_cycle`: no hay ciclos con exactamente dos rachas de pasos impares y
dos de pares. Simons lo probó en 2005; la prueba que formalizamos es elemental y la armamos acá, sin acceso a los papers (Simons
publicó en 2007 una "prueba simple" que no pudimos leer; la nuestra puede coincidir con ella). La idea:

- Cada racha impar de largo $k$ que empieza en $n$ multiplica el producto $\prod (1 + 1/(3x))$ por exactamente
  $1 + (1 - (2/3)^k)/n$.
- Con las dos ecuaciones de las rachas (como la de Davison) se ve que el inicio $n_1$ de la racha más corta es
  enorme: $n_1 \ge 1/E$, con $E = 2^{K+L}/3^K - 1$. Y el otro inicio cumple $n_2 \ge 2^{k_2} - 1$.
- Juntando: $E \le 3^{k_1}/(2^K - 3^{k_1}) \lesssim (3/4)^{K/2}$, exponencialmente chico en la cantidad $K$ de
  pasos impares.
- La cota de Rhin dice que $E$ no puede ser tan chico salvo para $K$ chico, y ya sabemos que $K \ge 15\,601$.

Como en Steiner, la cota de Rhin entra como hipótesis explícita (no verificamos el umbral exacto en la fuente).

### Sin el umbral de Rhin: Laurent

> Código: `Collatz/LaurentCycles.lean`.

La cota de Rhin tiene un umbral $H_0$ que no pudimos verificar en la fuente original. En la ronda 18 la cambiamos por
una cota de **Laurent (2008)** para formas lineales en dos logaritmos. Es mucho más débil: dice que
$|u_1 \log 2 - u_2 \log 3|$ no baja de $e^{-28\,(\log u_1)^2}$ (más o menos), en lugar de una potencia de $u_1$. Pero
vale para **todo** $u_1$, sin umbral.

¿Por qué alcanza algo tan débil? Porque ya sabemos que un ciclo tiene al menos $K \ge 190\,537$ pasos impares. Las
ecuaciones de los 1- y 2-ciclos piden que $2^{K+L}/3^K - 1$ sea del orden de $(3/4)^{K/2}$, exponencialmente chico en
$K$, mientras que Laurent sólo permite algo como $e^{-28 (\log K)^2}$. Para $K$ grande, lo exponencial gana: con
$K \ge 190\,537$ la cuenta cierra. **[Lean, condicional a Laurent]** `Laurent.no_one_cycle` y `Laurent.no_two_cycle`.

**[Literatura]** La cota de Laurent no está demostrada en Lean: es un resultado del método de Baker y entra como
hipótesis `LaurentBound`. La verificamos en el paper original (Corolarios 1 y 2, Tabla 1): `LaurentBound` es más débil
que el Corolario 2 aplicado a $\alpha_1 = 3$, $\alpha_2 = 2$ ($D = 1$, $\log A_1 = \log 3$, $\log A_2 = 1$), porque
$25{,}2 \log 3 < 28$ y $\max\{\log b' + 0{,}38, 10\} \le \max\{\log(2u_1) + 0{,}38, 20\}$.

### Tres subidas: tampoco (con Laurent)

> Código: `Collatz/ThreeCycle.lean`.

**[Lean, condicional a Laurent]** `ThreeCycle.no_three_cycle`: no hay ciclos con exactamente tres rachas impares. La
prueba tiene tres pasos.

1. **Identidad exacta.** Una racha de $k$ impares y $l$ pares que va de $n$ a $n'$ cumple
   $2^{k+l}(n'+1) = 3^k(n+1) + (2^{k+l} - 2^k)$. Encadenando las tres rachas, con $X = n_1 + 1$ y
   $D = 2^{K+L} - 3^K$:
   $$X D = R_2 R_3\, b_1 + R_3 P_1\, b_2 + P_1 P_2\, b_3,$$
   donde $P_i = 2^{k_i+l_i}$, $R_i = 3^{k_i}$, $b_i = P_i - 2^{k_i} < P_i$.
2. **Integralidad.** $2^{k_1}$ divide a $3^{k_1}(n_1 + 1)$, así que divide a $n_1 + 1$: $X \ge 2^{k_1}$. Juntando,
   $D/2^{K+L} \le 2^{-k_1}(1 + r_3 + r_3 r_2)$ con $r_j = 3^{k_j}/2^{k_j+l_j}$, y lo mismo para las otras dos rachas.
3. **Un programa lineal.** En logaritmos, $\log_2 r_j \le 0{,}585\, k_j$ y $\sum_j \log_2 r_j \le 0$. El mejor de los tres
   exponentes es siempre $\ge 0{,}196\, K$ (es el óptimo de un programa lineal). Lean usa $3K/16$ y `linarith` revisa
   los 27 casos (`lp3`).

Así $2^{K+L}/3^K - 1 \lesssim 6 \cdot 2^{-3K/16}$, que con $K \ge 190\,537$ contradice la cota de Laurent. Con cuatro
rachas el exponente es $0{,}110$, que todavía alcanzaría; con cinco, $0{,}065$, ya no.

**[Literatura]** Simons y de Weger (2005) descartaron hasta 68 rachas, y Hercher (2023) hasta 91, con formas lineales
en logaritmos, reducción de retículos y cómputo. Lo nuestro es una prueba elemental, verificada en Lean, para tres.

### Una lección sobre la memoria

La primera versión de este cálculo colgó la computadora varias veces. El kernel guarda todos los resultados
intermedios hasta terminar cada teorema, y le habíamos pedido verificar bloques grandes en 16 archivos **en
paralelo**: unos 3,4 GB por bloque, por 16, en una máquina de 16 GB. La versión final usa 2048 teoremas chicos
(0,65 GB cada uno), encadenados para que se compilen a lo sumo dos a la vez. Tarda unos 30 minutos, una sola vez.
La moraleja vale para cualquier verificación grande: medir primero y lanzar con un "guardián" que frene si se acaba
la memoria.

## Qué es nuestro y qué no

- **[Literatura]** El método (descenso + fracciones continuas) es de **Eliahou (1993)**, que con verificación hasta
  $2^{40}$ obtuvo $k \ge 17\,087\,915$. Nuestro script reproduce ese número exacto. El número 15 601 **no es
  nuevo** como cota: es mucho más débil que las conocidas.
- Lo nuestro es la **verificación formal completa en el kernel**, sin hipótesis ni programas externos.
  CollatzForge ya tenía 2301 (con verificación hasta 600 001). El descenso en lugar de la convergencia lo subió a
  15 601.
- **[Lean]** La combinación de la cota de Laurent con $K \ge 190\,537$ para descartar 1- y 2-ciclos sin
  umbral es nuestra; los teoremas (Steiner 1977, Simons 2005) no.
- **[Lean]** La prueba de que no hay 3-ciclos (identidad por tramos + programa lineal + Laurent) es nuestra; no la
  encontramos en la literatura (búsqueda no exhaustiva).
- La cota crece más o menos como $\sqrt{M}$ (con saltos, según los convergentes). Ninguna cantidad de cómputo convierte "muy largo" en "imposible". Para eso
  hace falta una idea.

## Ejercicios

1. (Papel) Supongamos un ciclo con un solo impar $n$ ($k = 1$). Mostrá que $2^A = 3 + 1/n$ obliga a $n = 1$. (Es
   el ciclo trivial.)
2. (Papel) Con $k = 2$: mostrá que $2^A = (3 + 1/n_1)(3 + 1/n_2)$ obliga a $A = 4$ y llegá a una contradicción
   para $n_1, n_2 > 1$.
3. (Papel) ¿Por qué el ciclo de $-5$ (capítulo 1) no contradice la ecuación? Calculá $\prod (3 + 1/n_i)$ para
   $n_i \in \{-5, -7\}$.
4. (Computadora) Calculá los convergentes de $\log_2 3$ y verificá que, con $M = 81\,788\,928$, el primer $k$ que
   admite un $A$ es 15 601.
5. (Computadora) ¿Qué $M$ haría falta para obligar a $k \ge 31\,867$?
