# Laboratorio de ideas: hacia una prueba completa de Collatz

Iniciado el 2026-11-23. Objetivo: la conjetura completa, no resultados laterales.

## Protocolo
1. **Idea completa**: debe decir cómo descarta *a la vez* los ciclos no triviales y la divergencia
   (o por qué una mitad se reduce a la otra).
2. **Filtro de barreras** (`PLAN.md`): ¿falla para `5n+1`? ¿usa `n > 0`? ¿va más allá de mod `2^k`
   y de "casi todos"? ¿usa algo específico de `3n+1`?
3. **Prior art**: casi todo se intentó; buscar antes de invertir.
4. **Experimento en Python** que podría refutarla.
5. **Lean** sólo para lo que sobreviva. Lean es el juez final.
6. **Registro del fracaso** con su causa exacta (un archivo por idea en `Ideas/`).

## Lecciones de Riemann / cuasi-Riemann (nov. 2026)
- Cuasi-RH (OpenAI): "no necesitó conceptos nuevos"; combinó un ingrediente existente poco explotado
  (fórmula de Dunn–Radziwiłł 2021). ⇒ **Minar la literatura en busca de herramientas que casi alcanzan.**
- RH (Alpoge + Claude, sin verificación independiente aún): entregada como biblioteca de Lean.
  ⇒ **El kernel como juez permite aceptar pruebas que nadie entiende del todo.**

## Dos hechos que toda prueba tiene que usar
- **Divergencia ⇒ estadística atípica.** Una órbita divergente promedia ≤ `log₂3 ≈ 1,585` divisiones por 2
  por paso impar (Forge: `divergent_dose_density`), cuando lo típico es 2. En `5n+1` la órbita *típica*
  diverge (alcanza con < `log₂5 ≈ 2,32`), así que una prueba tiene que explotar que en `3n+1` divergir exige
  ser atípico.
- **Ciclos ⇒ aproximación diofántica.** Un ciclo con `k` impares y `A` doses exige
  `0 < A − k·log₂3 ≤ k·log₂(1 + 1/(3·mín))`; las cotas actuales vienen de las fracciones continuas de `log₂3`.

## Ronda 1 (triage)

| # | Idea | Veredicto | Causa |
|---|---|---|---|
| 1 | Subir el "casi todos" de Tao a "todos" vía el árbol inverso: el conjunto `C` de contraejemplos es cerrado hacia adelante y hacia atrás; si tuviera densidad positiva, contradiría a Tao | **muro conocido** | Tao no distingue "baja de `f(n)`" de "llega a 1": `C` tiene mínimo `c₀` y sus órbitas bajan hasta `c₀`, compatible con Tao. Krasikov–Lagarias dan ≥ `x^0,84` elementos en un árbol, no densidad positiva |
| 2 | Función potencial calculada por autómata con pesos (generaliza la reescritura) | **bloqueada / sin resultados** | Barrera de Nashida (naturales, árticas) + nuestra búsqueda racional `d = 2` vacía (`vecinos_de_T.md`) |
| 3 | Conjugación 2-ádica (Lagarias, Bernstein): todo vector de paridad infinito lo realiza un único entero 2-ádico; divergencia ⇔ un vector atípico se realiza por un natural | **reformulación** | Equivale a la conjetura de periodicidad de Lagarias; no da palanca nueva por sí sola |
| 4 | Ciclos: método de Simons–de Weger (`m` picos) para todo `m` | **muro** | Necesita cotas de formas lineales en logaritmos (Baker) uniformes en `m`; abierto |
| 5 | **Rigidez / equidistribución**: una órbita divergente tiene estadística mod `2^j` atípica; si un teorema de rigidez forzara a toda órbita divergente a equidistribuirse, contradicción | **viva, por evaluar** | Usa el hecho de atipicidad (pasa el filtro de `5n+1` en principio). Riesgo: equidistribución de UNA órbita determinista es del tipo "normalidad de números concretos", que nadie sabe probar. Ingredientes candidatos: Furstenberg ×2×3, Host, Rudolph–Johnson; el mapa no es una acción de grupo |
| 6 | **Minería de ingredientes** (lección cuasi-RH): barrer resultados recientes (2015–2026) cercanos — dinámica 2-ádica/3-ádica, S-unidades, sumas de dígitos en bases 2 y 3 (Mauduit–Rivat y sucesores), sucesiones automáticas — buscando uno que casi alcance | **viva, por hacer** | Es un proceso, no una idea; produce candidatos para la ronda 2 |

## Ronda 1, idea 6: minería de ingredientes (2026-11-23) — resultado

Fuentes: Tao 2011 (blog, Littlewood–Offord y potencias de 2 y 3), Chang 2026 (arXiv:2603.11066),
Drmota–Spiegelhofer 2025 (arXiv:2501.00850), Spiegelhofer 2021 (arXiv:2105.11173), búsquedas sobre ×2×3 y Tao 2019.

- **Ciclos, forma precisa** (Böhm–Sontacchi, en Tao 2011): no existen `k ≥ 1` y `0 = a₁ < … < a_{k+1}` con
  `(2^{a_{k+1}} − 3^k)·n = Σᵢ 3^{k−i} 2^{aᵢ}` y `n > 1`. Es una afirmación **puntual de no divisibilidad**.
  Littlewood–Offord da equidistribución módulo `q = 2^a − 3^k`, pero no puede excluir el residuo 0.
  Según Tao, una prueba necesita teoría de trascendencia o una "separación exponencial" nueva entre potencias de 2 y 3.
  Problema de juguete que propone: los dígitos en base 3 de `2^n` (Erdős; Dimitrov–Howe: un contraejemplo
  necesita ≥ 25 potencias de 3).
- **Dígitos en bases 2 y 3**: Drmota–Spiegelhofer prueban que `(s₂(n), s₃(n))` toma casi todos los pares (densidad).
  Son resultados **distribucionales** (Baker + subespacio p-ádico). No tocan la no divisibilidad puntual.
- **×2×3**: progreso reciente (Rudolph–Johnson "sin dinámica", 2026), pero sin puente directo con Collatz;
  el mapa de Syracuse no es una acción de grupo.
- **Tao 2019**: sin mejoras; él mismo dice que pasar de "casi todos" a una cota absoluta es tan difícil como la conjetura.
- **Chang 2026 (antecedente directo de este laboratorio)**: colaboración humano + Claude + GPT, 233 páginas, 29 enfoques,
  ~630 "resultados formales" (no verificados en ningún asistente de pruebas, por lo que pude ver). Su conclusión
  ("Paradigm Exhaustion"): todos chocan con el mismo obstáculo, la **brecha distribucional → puntual**.

**Conclusión:** no apareció ningún ingrediente que "casi alcance" al estilo cuasi-RH. Todas las herramientas fuertes
cercanas son distribucionales; lo que falta es siempre un enunciado puntual (una órbita, una divisibilidad).
Cualquier idea de la ronda 2 tiene que atacar esa brecha de frente, o no vale la pena.

## Ronda 2, opción 1: catálogo de Chang (2026-11-23)

Leído de arXiv:2603.11066v6, §13 (lista de los 29 paradigmas) y §F.2. Su "Teorema 13.1" no es un
teorema matemático, es una evaluación: los 29 dan resultados de densidad 1 y mueren en el paso a "todo n".
**Coincidencias con nuestra ronda 1:** idea 1 = su #13 (amplificación de Tao) y #14 (Borel–Cantelli);
idea 2 = #16 (potencial 2-ádico) y #6 (autómatas); idea 3 = #3, #15 y #22 (2-ádicos); **idea 5 = su #4
(rigidez de medidas: inaplicable, porque ×3+1 ≠ ×3 y el exponente es variable)**. Las cuatro ya estaban muertas.

Otros callejones registrados por ellos (a evitar): espectral (gap uniforme ⇒ equidistribución, no órbitas
individuales), S-unidades/subespacio (aparecen primos fuera de {2,3}), Baker (ya capturado por fracciones continuas),
martingalas, criba modular (bypass de Mersenne: `2^L − 1` sobrevive a profundidad `L − 1`), Fourier booleano,
compacidad en ℤ₂, coalescencia de órbitas, suma de dígitos (sólo en esperanza), Iwasawa, LLL, entropía.

Lo abierto que dejan: (a) **divergencia**: ¿puede un natural sostener infinitas rondas "sin descenso"
manteniendo compatibles sus polinomios de acarreo a toda escala? ("no hay obstrucción combinatoria de
profundidad finita"); (b) **ciclos**: obstrucción de logaritmo discreto (`2^{v_j} ≡ T_j mod D`, `v_j ∈ [0, F]`),
100 % de bloqueo computacional para `L ≤ 500`, sin prueba para todo `L`.

**Advertencias:** nada está verificado en un asistente de pruebas; abunda el lenguaje de "teorema" para
evaluaciones; 630 "resultados" sin prueba de la conjetura. Lección para nosotros: el volumen no es progreso.

**Qué deja vivo:** sólo métodos *puntuales por naturaleza*, que no pasen por densidad:
1. certificados de terminación (reescritura; son puntuales, pero tienen la barrera de Nashida en las clases simples);
2. no divisibilidad para ciclos (Tao: trascendencia o separación nueva entre potencias de 2 y 3);
3. problemas de juguete puntuales (Erdős: dígitos ternarios de `2^n`) como entrenamiento del músculo que falta.

## Ronda 3: certificados de terminación con etiquetado semántico aritmético (2026-11-23)

Idea: etiquetar `𝒯` con el valor del prefijo mod `m` (modelo de Zantema: `[▷] = 1`, `[f]x = 2x`, `[t]x = 2x+1`,
`[d]x = 3x+d`, `[◁]` constante; 𝒯 termina ⇔ 𝒯_m termina) y buscar matrices sobre el sistema etiquetado.
Está fuera del alcance declarado de Nashida e inyecta la información mod 3 que usa su barrera.
- `scripts/labelled_neighbors.py`: reglas etiquetadas que NO aparecen en ciclos de los vecinos 3x−1 / 3x−3
  (en lo explorado): `m = 2`: 1/19; `m = 3`: 0/27; `m = 4`: 5/35; `m = 8`: 22/67; `m = 9`: 33/75
  (con `m` grande hay más porque los ciclos de los vecinos tocan pocos valores: el filtro sólo no las descarta).
- `scripts/labelled_search.py` (z3, matrices naturales EWZ): `m ∈ {2,3,4}, d = 1, B = 6`: **unsat**;
  `m = 2, d = 2, B = 3`: **unsat**; `m = 3, d = 2, B = 3`: unknown. Control positivo (sin reglas de inicio): sat.

**Lo que aprendimos (más importante que el resultado):** eliminar una regla etiquetada `ρ_x` es el teorema
"en toda derivación infinita, `ρ` se aplica con prefijo ≡ `x` (mod `m`) sólo finitas veces". Para una órbita
divergente, que recorrería todos los residuos (equidistribución), eso es tan difícil como Collatz. **Toda
eliminación informativa de una regla es tan difícil como la conjetura**; las que no lo son resultan triviales.
Es la brecha densidad → puntual en versión reescritura: un certificado de terminación de `𝒯` *es* una prueba,
con forma de función potencial calculada por un autómata con pesos, y nada indica que exista uno de tamaño razonable.
Las búsquedas chicas no pueden encontrarlo salvo que exista una estructura que nadie vio.

## Ronda 4: obstrucción de logaritmo discreto de Chang para ciclos (2026-11-23) — colapsa

Leído en Chang §(vi), resultados 591–630. Ecuación del ciclo `m·D = Q`, `D = 2^E − 3^L`, `F = E − L`.
- "`D > 2^F` para todo `L ≥ 3`" equivale a `β = E − L·log₂3 > −log₂(1 − 2^{−L})`: una cota inferior de forma
  lineal en logaritmos (Laurent 2008) más cómputo hasta `L ≤ 2500`. Correcto pero modesto.
- El "bloqueo del 100 %" es sólo para ciclos cuya sucesión de divisiones por 2 es **constante por tramos con
  `k ≤ 3` tramos** (`k = 2` hasta `L ≤ 500`, `k = 3` hasta `L ≤ 30`), verificado computacionalmente.
- **Eso es más débil que lo conocido:** los ciclos de `m` picos de Steiner (1977, `m = 1`, todo `L`),
  Simons–de Weger (2005, `m ≤ 68`, luego 76) y **Hercher (2023, JIS 26: no hay `m`-ciclos con `m ≤ 91`, todo `L`)**
  cubren justamente las sucesiones con pocos tramos, para toda longitud, vía Baker + reducción con LLL/fracciones continuas.
- El caso general (cualquier cantidad de tramos) es el problema de ciclos completo.

**Conclusión:** la "pregunta abierta" de Chang sobre ciclos es una versión más débil de resultados publicados; atacarla
es atacar los ciclos en general, cuyo estado del arte es Hercher `m ≥ 92` (y `≥ 1,1·10¹¹` impares con verificación a `2^71`).
Cualquier avance real exige una idea para ciclos con **muchos** tramos, donde Baker deja de servir porque la forma
lineal tiene `m` términos.

## Ronda 5: problema de juguete de Erdős (dígitos ternarios de 2^n) (2026-11-23)

Estado: el enunciado completo (sólo 1, 4, 256 sin dígito 2) y la versión débil (finitas excepciones) están **abiertos**.
Computacional: `n ≤ 2·3^45` (Saye 2022, JIS 25). Teoremas: `#{n ≤ X excepcionales} ≤ 1,62·X^{log₃2}` (Narkiewicz 1980;
Lagarias 2009 lo extiende a `λ·2^n` 3-ádico), dimensiones de Hausdorff de los conjuntos excepcionales (Lagarias);
Dimitrov–Howe (arXiv:2105.06440): 1, 4, 256 son las únicas potencias de 2 que son suma de ≤ 25 potencias distintas de 3,
con congruencias elementales. Idowu (arXiv:2610.03789, sin arbitrar): reformulación con repunits, sin prueba.

Blanco natural: la pregunta abierta de Lagarias, `O(X^β)` con `β < log₃2`, combinando el método de los dígitos finales
(3-ádico: `2^n mod 3^k` depende de `n mod 2·3^{k−1}`) con el de los iniciales (rotación por `θ = log₃2`).
Análisis: restringir la rotación a la progresión `n ≡ r (mod 3^k)` exige controlar la discrepancia de `m·(3^k θ) mod 1`,
o sea los dígitos en base 3 de `hθ` a partir de la posición `k`. Baker sólo da corridas `≤ (C−1)k`, inútil.
Hace falta información tipo **normalidad de `log₃2` en base 3** (órbita ×3 de `θ`): barrera de Furstenberg.

## Síntesis de las cinco rondas

Todas las vías terminan en el mismo problema: **probar algo sobre la estadística de UNA órbita concreta**:
- Collatz (divergencia): la órbita de Syracuse de un número (Chang: "brecha distribucional → puntual");
- Collatz (ciclos con muchos picos): no divisibilidad sin herramienta diofántica (Baker sirve sólo con pocos picos);
- reescritura: toda eliminación informativa de una regla equivale a controlar residuos a lo largo de una órbita;
- Erdős: la órbita ×3 de `log₃2` (normalidad);
- Furstenberg ×2×3: órbitas individuales.

La matemática actual no tiene herramientas para enunciados puntuales de este tipo en ningún caso conocido. El
laboratorio no encontró una vía con chances razonables. Los resultados verificados del proyecto (Lean) son
reformulaciones, barreras y cotas, no avances hacia la prueba.

## Próximos pasos
- Idea 5: precisar qué teorema de rigidez haría falta y en qué espacio, y ver numéricamente cuán atípica
  es una órbita larga "forzada" (vectores de paridad con densidad alta realizados por Terras).
- Idea 6: búsqueda bibliográfica dirigida (sumas de dígitos simultáneas en bases 2 y 3 es el candidato
  más natural: un número tiene que "verse" a la vez en ambas bases).

## Ronda 6: deformar el análogo resuelto de 𝔽₂[x] hacia ℤ, agregando acarreos (2026-11-23) — viva
Detalle en `Ideas/acarreos.md`. En 𝔽₂[x] la conjetura está demostrada (Hicks–Mullen–Yucas–Zavislak 2008) y equivale
a 3n+1 **sin acarreos** (Monks 2025). Primera familia, `ℤ[2^{1/d}]` (acarreo diferido): todo diverge para `d ≥ 2`
(se pierde la contracción arquimediana); descartada. Segunda, `C_k` (acarreos que mueren tras `k` posiciones):
interpola entre 𝔽₂[x] (`k = 0`) y ℤ (`k = ∞`). No se observa divergencia para ningún `k`, hay ciclos espurios y,
para `k = 2` y `k ≥ 4`, excursiones lineales como en ℤ. Pasa el filtro 5n+1 para `k ≥ 4`.
**Cerrada:** no hay potencial local monótono para `C_2` (LP infactible hasta ventanas de 7 bits; `C_0` factible, Collatz
infactible). Todos los `C_k` son biyecciones de ℤ₂ que conservan la medida, conjugadas al shift como Collatz: la
dificultad aparece completa con acarreos de largo 2. Lo que distingue los problemas es sólo la positividad y el tamaño arquimediano.

## Ronda 7: Berg–Meinardus / Opfer (análisis complejo) (2026-11-23) — cerrada
Detalle en `Ideas/berg_meinardus.md`. `K = ker U ∩ ker V` ≅ funciones constantes en las componentes del grafo de
Collatz: la condición de holomorfía es vacía (coeficientes 0/1), y la formulación es "el grafo es conexo" en otro idioma.
El hueco de Opfer (2011): su algoritmo de aniquilación es el mapa de Collatz comprimido (verificado para ℓ < 2·10⁵),
así que su Teorema 4.17 es la conjetura: la prueba es circular. Szegő y Mahler/Cobham (Adamczewski–Bell) no aplican.
**Síntesis de las rondas 6–7:** en todas las traducciones probadas (2-ádica, polinomial, acarreos, analítica), el problema
se ve igual o se vuelve trivial. Lo que nunca viaja es la interacción entre el tamaño real y la estructura 2-ádica.

## Ronda 8: triage contra la literatura de rStation (2026-11-25) — las tres direcciones, cerradas o sin herramientas
Detalle de lectura en `docs/prior_art_rstation.md`. Después de leer rStation (229 papers), quedaban tres direcciones
"abiertas". Triage de cada una:

1. **Certificados que leen desde la cifra más significativa** — *cerrada en lo esencial*.
   - **Árticos (max-plus):** collatz_53 cubre los dos sentidos de lectura, sin condición de fin, para las cuatro clases
     abiertas de YAH; tres de ellas ya estaban en Nashida (Cor. 8.1).
   - **Naturales (suma-producto):**
     - collatz_45: lectura desde la cifra menos significativa (LSB), pesos finales positivos;
     - collatz_60: cualquier sentido de lectura si `Γ_lo > 0`, y dimensión 2 para `H`;
     - collatz_59: para `H` (clase `{5,7}`), ninguna interpretación natural monótona elimina reglas, en cualquier
       dimensión.
   - **Con signo:** collatz_86 (pares fuertemente irreducibles y proximales).
   - **Lo que queda:** naturales reducibles con `Γ_lo ≤ 0` y pesos finales nulos para `{1}`, `{5}`, `{7}`; técnicas
     combinadas (pares de dependencia, otras técnicas antes). Cualquier certificado que sobreviva tendría productos
     0/1 y crecimiento polinomial en el largo (tipo Teorema 1 de collatz_59). Eso es casi "contar patrones", y las
     sumas por ventanas ya están excluidas (collatz_98, collatz_208).
   - **Veredicto:** rincones técnicos; poco valor esperado como vía de prueba.
2. **Usar la positividad a escala 2-ádica fina** — *abierta, pero sin herramientas*.
   - Todo certificado conocido muere en ciclos negativos: `−1`, `−5`, `−17` y sus "sombras" (collatz_32 §6,
     collatz_162, collatz_3, collatz_40 §6).
   - Nadie tiene un mecanismo constructivo que distinga los positivos de los puntos periódicos negativos que se
     acumulan a toda profundidad. Es el "tamaño vs. 2-ádico" de nuestras rondas 6–7, dicho de otra forma.
   - **Veredicto:** es donde está la dificultad, no una vía.
3. **Cifras iniciales de órbitas individuales** — *resuelta en la forma automática, y no distingue 3x+1 de 5x+1*.
   - collatz_203 prueba que toda palabra aparece en las cifras iniciales de toda órbita no eventualmente periódica,
     en toda base. Con collatz_66, ningún conjunto automático invariante y sin ciclos certifica divergencia.
   - Pero collatz_66, Teorema B, muestra que todo esto vale igual para `5x ± 1`. No usa la deriva negativa
     `log(3/4)`, que es la propiedad que separa a Collatz.
   - **Veredicto:** cerrada como vía.

**Síntesis de la ronda 8.** Los métodos de estados finitos (potenciales, autómatas, interpretaciones matriciales de
cualquier semianillo razonable, ventanas, cifras iniciales) están mapeados y cerrados con teoremas. Los únicos
ingredientes que separan a 3x+1 de 5x+1 y de los ciclos negativos son la **deriva negativa** (arquimediana) y la
**positividad**. Ningún método conocido los combina para una sola órbita.

Opciones realistas para el proyecto:
- **(a) Contribuciones formales.** Verificar en Lean barreras que hoy sólo están en papel, como el Teorema A/B de
  collatz_32 o el lema de separación de collatz_40. Son resultados nuevos *como verificación*, no avances hacia la prueba.
- **(b) Exploración de la dirección 2.** Estudiar numéricamente cómo los enteros positivos evitan las sombras de los
  ciclos negativos. Es heurístico y de largo plazo.

## Ronda 9: Tao con f constante (2026-11-26) — cerrada (brecha medida)
Detalle en `Ideas/tao_constante.md`. Con M2 (densidad positiva de predecesores), Collatz ⟺ casi todo `n` llega a 1:
la conjetura es el teorema de Tao con `f` constante. Paso 1 verificado en Lean (`Collatz/Density.lean`,
`collatz_iff_density_one`, `collatz_iff_upperDensity_one`, con M2 como hipótesis explícita `PredDensity`).
Paso 1b: versión con densidad logarítmica (`collatz_iff_logDensity_one`). La equivalencia ya la publicó Lech Mazur
(blog de Tao, 6/9/2026); lo nuestro es la verificación formal. Paso 2 (lectura de Tao): un contraejemplo `m*` fuerza
densidad excepcional `ε(m*) ≥ c_a ≍ 1/m*` (densidad de un árbol de predecesores, medida en `scripts/tree_density.py`),
y Tao da `ε(N₀) ≪ (log N₀)^{-c}` (pérdida en la Prop. 1.17, decaimiento `n^{-A}` de Fourier de Syracuse).
**Brecha exponencial**: el muro de "una sola órbita" con número. El filtro 3x−1 no aplica (se corrigió). Cerrada como vía.

## Ronda 10: certificados en dos bases (2026-11-26) — cerrada para potenciales locales
Detalle en `Ideas/dos_bases.md`. Potenciales `log n + ventanas binarias + ventanas ternarias` con descenso en cada paso
de Syracuse: todos infactibles en la búsqueda por muestras (`scripts/two_base_potential.py`); sin piso de pesos, (6,0) y
(6,4) dan exactamente el mismo déficit (el ternario no aporta). Estructura: las cifras ternarias bajas codifican las
últimas valuaciones, así que la parte de borde es un potencial de residuos mod `6^k` más tamaño acotado, y eso lo matan
las sombras del ciclo de −1 (`n = 2^K m − 1`: residuo fijo, `log` creciente). Test exacto (`scripts/two_base_exact.py`,
autómatas validados contra cálculo directo): déficit **exactamente 1 bit por paso impar**, igual con una base que con dos;
el óptimo es la potencial trivial (largo en bits). `−1` es punto fijo 2-ádico y 3-ádico a la vez: sus sombras `6^K m − 1`
se ven quietas en las dos escrituras. Leer en dos bases no rompe la barrera de signo.

## Ronda 11: cuatro ideas "fuera de la caja" en paralelo (2026-11-26) — las cuatro cerradas
Cuatro agentes en paralelo, uno por opción; verifiqué por mi cuenta un dato central de cada uno.
- **A, potenciales no locales** (`Ideas/potenciales_no_locales.md`, `scripts/nl_*.py`). Descenso por bloques: refutado
  con testigos periódicos (ya cubierto, más fuerte, por rStation collatz_208). Rasgos de cola: `log₂ n + c·(tira final de
  unos)` falla en el 14,3 % de los impares (verificado aparte: 14,2–14,4 % a 30, 60 y 120 bits); agregar distancias a −5 y
  −17 empeora, y hay infinitos ciclos racionales crecientes (−19/11, −65/49, …) cuyas sombras ningún conjunto finito de
  rasgos paga. Ingrediente mínimo: la excursión futura máxima `G_ε`; que sea finita en todo `n` **es** "no hay divergencia".
- **B, dinámica holomorfa** (`Ideas/dinamica_holomorfa.md`, `scripts/hol_*.py`). En una extensión entera, las derivadas
  en los enteros son datos libres: la teoría devuelve lo que uno le pone y no distingue 3x+1 de 5x+1. Con la extensión
  ingenua, el multiplicador de un ciclo es `∏ 1/(1 + 1/(3nᵢ))` (verificado: 3/2 para −1, 9/8 para −5), que es la ecuación
  del ciclo; y "no hay divergencia ⟺ ℤ⁺ ⊂ Fatou" es la conjetura. LSW no se pudo leer (sólo por la reseña de Lagarias).
- **C, inducción reforzada** (`Ideas/induccion_reforzada.md`, `scripts/ind_*.py`). Ninguna regla finita cierra: sólo ve
  residuos 2-ádicos y 3-ádicos, y hay puntos **mixtos** (−1 en ℤ₂ y 0 en ℤ₃; también −5 y −17) que hacia adelante son
  sombras de ciclos negativos y hacia atrás no tienen predecesores. No bajan con ningún camino no dirigido de radio ≤ 44
  (verificado aparte a radio 24 sin tope). La inducción no dirigida (adelante y atrás en el grafo) baja la supervivencia
  de 5,5 % a 2,4 % pero se estanca. Abierta: conjetura C1 (implicaría que ningún radio alcanza).
- **D, la familia 3x+a** (`Ideas/familia_3xa.md`, `scripts/fam_*.py`). La familia es una partición de los ciclos
  racionales de 3x+1 por denominador; todo enunciado uniforme en `a` es combinación de conteos `c_e` y el caso `a = 1`
  aparece sólo en el módulo extremo: promediar sobre `a` lo diluye (brecha distribucional → puntual). Reproduce la tabla
  de Belaga–Mignotte para `d < 20000` (verificado aparte: los ciclos de 3x+5 son los de mínimos 1, 5, 19, 23, 187, 347).
  `a = 1` es el caso con más tipos de ciclo admisibles, no con menos.

**Síntesis de la ronda 11.** Las cuatro mueren en el mismo lugar que todo lo anterior, ahora visto desde cuatro lados:
una regla finita, una potencial, una extensión analítica o un promedio sobre la familia sólo ven datos locales (residuos,
derivadas, cifras) o promedios, y los ciclos negativos (y los racionales) con sus sombras son indistinguibles de los
positivos en esos datos. Lo que separa a los positivos es el **tamaño a lo largo de una órbita entera**, y ningún método
probado lo captura. El ingrediente mínimo de A lo dice sin metáfora: la potencial que funciona es la excursión futura de
la órbita, y su finitud es la mitad de la conjetura.

## Ronda 12: la barrera del punto mixto (2026-12-01) — probada y en Lean
Pendiente de la ronda 11 C: probar C1 y, si cerraba, formalizar la "barrera de Presburger".
- **C1 es un teorema** (`Ideas/induccion_reforzada.md`). El invariante: `u ≤ −1` y `b + 1 ≥ (c+1)(3/2)^{e(b)}`, donde
  `2^{e(b)}` es el denominador de `b`. No es cerrado por sí solo. Lo cerrado es "toda la órbita hacia adelante lo cumple":
  hacia adelante vale por definición, `y ↦ 2y` se chequea directo y `y ↦ (y−1)/3` usa el paso siguiente. El mismo truco
  corrige la prueba del Lema B, que tenía un hueco (`−4/3 ↦ −2/3`).
- **Lean** (`Collatz/MixedPoint.lean`, unas 415 líneas, axiomas estándar). `Mixed.ball_ge`: si `n ≡ −1 (2^(R+1))` y
  `n ≡ 0 (3^(R+1))`, todo `z` a distancia `≤ R` de `n` en el grafo no dirigido cumple `z ≥ n`.
  `Mixed.no_bounded_descent`: ningún `R` cumple "todo `n ≥ 2` tiene un número menor a distancia `≤ R`". Cómo se
  formalizó: estados enteros `u = A/3^s`, `b = B/2^t`. El lema de sombra dice que el camino entero toma las mismas
  decisiones que el par mientras `s, t ≤ R`.
- **Alcance honesto.** Mata toda regla de descenso de radio fijo (clases de restos más caminos acotados), hacia
  adelante o hacia atrás. No mata las reglas definibles en Presburger con caminos de largo no acotado: el nombre
  "barrera de Presburger" queda grande, y es mejor decir "barrera de radio acotado". La versión hacia adelante es
  clásica (`2^K − 1`). Una búsqueda corta encontró la barrera 2-ádica hacia adelante en preprints, no la mixta no dirigida.

## Ronda 13: C_3 por dentro (2026-12-02) — sin atajo
Elegida por el usuario entre tres caminos: un problema de juguete con el ingrediente que falta. Detalle en
`Ideas/acarreos.md` (sección "Ronda 13"), scripts `scripts/c3_*.{py,c}`.
- **Cabeza.** El crecimiento máximo de las cifras de arriba en t pasos impares es exactamente G(t) = ⌈3t/2⌉ para k = 2, 3
  (cálculo exacto con transductores, t ≤ 9) y ⌈t·log₂3⌉ para k ≥ 4. No hay t₀ con G(t₀) < t₀, que habría probado "C_3 no
  diverge". Sólo sale la reducción "una órbita divergente necesita ≥ 2/3 de impares", análoga a la clásica de Collatz.
- **Medio.** El autómata celular del medio es sobreyectivo: ninguna restricción local sobre las paridades futuras.
- **Vida.** Exhaustivo hasta L = 26: la vida máxima de C_3 es ~3,4 L y casi plana; la de Collatz, 10 → 22,7 L. Mecanismo
  propio de C_3: el **colapso de la cabeza** (una tira de unos arriba hace morir el acarreo y el número pierde varias
  cifras de golpe).
- **Conclusión.** C_3 es más disipativo que Collatz, pero probar que no diverge exige acoplar la cabeza con las paridades
  de abajo: la misma pared. El colapso de la cabeza no existe en ℤ, así que un éxito en C_3 por esa vía no se trasladaría.

## Búsqueda bibliográfica global (2026-12-02)
Cuatro búsquedas en paralelo (Collatz 2019–2026, resultados puntuales vecinos, problemas tipo Collatz resueltos, ciclos
diofánticos). Detalle y referencias en `docs/prior_art_global.md`. Ninguna aporta la herramienta puntual. Nuevo: la
**barrera de Dirichlet** para ciclos (ninguna cota sobre |2^N − 3^K|, ni con abc, excluye ciclos de todo largo; reproduce
exactamente nuestro 15 601), y la explicación de los casos resueltos (contracción, resonancia multiplicativa o tamaño no
arquimediano; 3x+1 no tiene ninguna). Candidatos: Flatto–Lagarias–Pollington / Akiyama–Frougny–Sakarovitch (teoremas
"toda órbita" para el mapa ×3/÷2 de Mahler), paradójicas de Rozier–Terracol, WFAR con marcadores de fin.

## Ronda 14: Flatto–Lagarias–Pollington → Syracuse (2026-12-02) — cerrada
Detalle en `Ideas/flp_mahler.md`. El teorema "toda órbita" de FLP para el mapa de Mahler es combinatoria de palabras
(Morse–Hedlund sobre los dígitos) más una hipótesis de ventana sobre las partes fraccionarias; la dinámica sólo entra en
"no periódica". Para Collatz el levantamiento existe (órbita divergente: nₖ + tₖ = ξ·Mₖ exacto, con la corrección tₖ
siguiendo el mapa 3x−1), pero no hay ventana que violar: la identidad vale para cualquier sucesión de paridades. La misma
pared.

## Ronda 15: el "anfitrión" del contraejemplo (2026-12-02) — cerrada
Idea tomada del relato de RH con IA: catalogar lo que se sabe de un contraejemplo mínimo y buscar pares de propiedades
incompatibles. Detalle en `Ideas/anfitrion.md`. (1) Las propiedades de palabra (2-ádicas) nunca chocan entre sí: el
3x+1 2-ádico es conjugado al shift completo. (2) Experimento `scripts/host_rational_cycles.py`: de las 25 clases
forzadas en Lean, 6 no las evita ningún ciclo racional positivo (usan el signo; −1 evita varias) y 19 las evita algún
ciclo de 3x+d (usan la integralidad, vía los pins). (3) Para divergencia la integralidad no entra: un argumento armado
con el catálogo probaría lo mismo para todo 3x+d. (4) Para ciclos, `scripts/host_S_mod_D.py`: S mod p (p | 2^A − 3^k)
es casi uniforme y el residuo 0 está sobrerrepresentado (rotaciones de ciclos de 3x + D/p): ningún invariante local.

## Ronda 16: cuatro direcciones en paralelo (2026-12-02)
1. **Rigidez de palabras de ciclo** (`Ideas/rigidez_ciclos.md`): Fernández–Ibáñez (2026) prueban que la palabra de
   Christoffel es el único máximo del mínimo del ciclo; pero los casi-máximos tienen entropía positiva
   (≈ 0,979(1−θ) bits por paso impar para x_min ≥ θ·máx). Con k = 72 057 431 991 (el primer k donde el máximo supera
   2⁷¹, que coincide con nuestra cota condicional en Lean) sobreviven ≳ 2^(1,7·10¹⁰) palabras. **Barrera**: el tamaño no
   fija S.
2. **Antihydra** (`Ideas/antihydra.md`): hₙ = ⌈K(3/2)ⁿ⌉ es impar ⟺ {ξ(3/2)ⁿ} ∈ [0,1/2) (ξ = K/2): la ventana de Mahler,
   pero la parada depende de la frecuencia de visitas, no de quedarse adentro. FLP, Lu–Zheng, Dubickas no dicen nada.
   Reproducido hasta 2³¹ pasos. Seis pruebas de aceptación para herramientas puntuales.
3. **Filtro de ideas** (`scripts/idea_filter/`, `Ideas/filtro_ideas.md`): adversarios concretos (sombras de −1, −5, −17,
   punto mixto, 5x+1, ciclos de 3x+d, C_2/C_4, ciclos racionales al azar) y criterios F1–F7 con fuente. Hecho clave: toda
   palabra periódica con 2^A > 3^k es un ciclo racional positivo, así que un argumento de ciclos sin integralidad no
   excluye nada. 47 ideas: 21 descartadas, 24 ya probadas, 2 sobrevivientes débiles (bloques paradójicos de
   Rozier–Terracol, vistos como sombras enteras debajo de ciclos racionales; certificados con pesos y marcadores de fin).
4. **Steiner en Lean** (`Collatz/Steiner.lean`): no hay 1-ciclos no triviales, condicional a la cota de Rhin como hipótesis
   explícita; incondicional para k ≤ 240.

## Ronda 17: bloques paradójicos de Rozier–Terracol (2026-12-03) — cerrada
Sobreviviente 1 del filtro. Detalle en `Ideas/paradojicos.md`. (1) **Sándwich por bloques**, en Lean
(`Collatz/Paradoxical.lean`): si 3^j < 2^k y T^k(n) ≥ n, algún impar del bloque es < C_{jk} = 1/(3(2^{δ/j} − 1)) ≈
j/(3δ ln 2), y n ≤ T^k(n) está en la órbita de ese impar. (2) Con eso, fuerza bruta en C hasta 1,4·10⁹
(`scripts/paradoxical_all.c`): **todo paradójico con j ≤ 970, de cualquier largo, es uno de los 593 de Rozier–Terracol**
(7 tipos, n ≤ 4614, k ≤ 92). (3) 588 de los 593 pasan por la órbita de 27; los otros 5 son el tipo (5,8) junto a 7. El
modelo de residuo uniforme falla por tipo (37 esperados contra 231). (4) La finitud de los paradójicos queda entre "no hay
ciclos" y "Collatz con tiempos O(log n) y excursiones polinomiales": cuenta visitas a números chicos, y para tipos largos
es la pregunta de ciclos con la barrera de Dirichlet. Cerrada, sin vía nueva.

## Ronda 18: la lista de pendientes, entera (2026-12-04)
Pedido del usuario: hacer los ocho pendientes de `PLAN.md` en una tanda.
1. **Sobreviviente 2 (certificados con marcadores de fin)**: cerrada. Ni siquiera certifica el control resuelto
   𝔽₂[x] (LP exacto, `λ* = 0` para `w ≤ 6`; testigos ralos `2^d + 1` con meseta `2d + 1`); el tiempo de parada no es una
   serie racional ni en 𝔽₂[x] (rango de Hankel ~φ^m). `Ideas/certificados_marcadores.md`.
2. **Barrera de Presburger**: probada en Lean. Ninguna función de rango con gráfico definible en Presburger baja en cada
   paso de `T` (`Collatz/Presburger.lean`, vía Ginsburg–Spanier de Mathlib; testigo: la sombra de −1). Cubre lo
   "lineal por clases de restos" con cualquier módulo, no sólo radio acotado. `Ideas/presburger.md`.
3. **Sin el umbral de Rhin**: 1- y 2-ciclos condicionales a una cota de Laurent (2008) que vale para todo `H`, mucho más
   débil que Rhin; alcanza porque `K ≥ 190 537` (`Collatz/LaurentCycles.lean`, usa `native_decide`). Cita verificada en la fuente el 2026-12-11 (Laurent 2008, Cor. 1 y 2, Tabla 1).
4. **m-ciclos, m ≥ 3**: sin prueba. Sondeo: con la integralidad débil `nᵢ ≥ 2^{kᵢ} − 1` no hay ciclos racionales de 3
   tramos para `18 ≤ K ≤ 40` ni en `K = 41, 53`; falta un "lema G3" análogo a `key_ineq`.
5. **Cotas de ciclos más altas**: el salto siguiente (10 781 274) pide descenso hasta ≈ 2^39,84, ~57× el cómputo de
   2^34. Inviable sin técnica nueva; no se hizo.
6. **C_3**: G(t) ≤ ⌈3t/2⌉ para todo t, por subaditividad desde G(2) = 3 (asistido por computadora, no en Lean).
7. **Kurtz–Simon Π₂-completo**: en Lean, con una definición explícita de Π₂ (forma normal de Kleene)
   (`Conway.allReachOne_pi2Complete`).
8. **`Collatz/Frontier.lean`**: atlas de enunciados abiertos (como `def`, sin `sorry`) y reducciones verificadas.
Balance: tres teoremas de barrera o de fidelidad nuevos en Lean (2, 3, 7), un atlas (8), un cierre (1) y dos
pendientes que siguen abiertos (4, 5). Nada acerca la prueba; 3 y 4 son lo más cercano a matemática nueva sobre ciclos.

## Ronda 19: el lema G3 (2026-12-04) — probado
No hay 3-ciclos, condicional a Laurent (`Collatz/ThreeCycle.lean`, `no_three_cycle`). Identidad exacta por tramos +
integralidad `2^{kᵢ} ∣ nᵢ + 1` + un programa lineal en los logaritmos (α₃ = 0,196 > 0,085; en Lean `lp3`, α = 3/16,
`linarith` en 27 casos). El mismo método da α₄ = 0,110: los 4-ciclos están al alcance; m ≥ 5 no sin subir K.
Detalle en `Ideas/ciclos_por_tramos.md`. Literatura: Simons–de Weger (m ≤ 68) y Hercher (m ≤ 91) con Baker y cómputo;
la prueba elemental de m = 3 no la encontramos (búsqueda no exhaustiva).

## Ronda 20: el motor de exploración (2026-12-11)
Vista de bosque: del 12 al 19 casi todo fue ciclos, que no alcanzan solos (`collatz_iff`). Motor de calidad-diversidad
(MAP-Elites sobre objeto × argumento, frente de Pareto, juez automático con las barreras del proyecto, jueces
adversarios de literatura y solidez): `scripts/explore/`, `Ideas/explorador.md`, mapa en `Ideas/explorador_mapa.md`.
Generación 1: 30 ideas, 36/56 celdas exploradas, 4 muertas con testigo, 2 cerradas por LP infactible. Candidatas:
barrera de Skolem (i6), Liouville 2-ádico para palabras de paridad (t1 + t3, lado divergencia), Kurtz–Simon en mapas
relativamente primos (i7). Lección: sobran barreras, faltan enfoques.
**Candidata t1 + t3, probada** (`Collatz/Liouville2.lean`, `Ideas/liouville2.md`): si las primeras `pj` paridades de `n`
repiten un bloque y `T^p n ≠ n`, `2^(pj)·2^k ≤ 2^p·3^k·(n+1)` (Liouville 2-ádico en ℤ); ninguna palabra de paridad empieza
con un cuadrado de período > 2,41·log₂(n+1) salvo en un ciclo; cuadrados iniciales arbitrariamente largos ⇒ ciclo. Con
Allouche–Davison–Queffélec–Zamboni (toda sturmiana empieza con infinitos cuadrados): ningún entero tiene palabra de
paridad sturmiana. Restricción de medida cero, del lado de la divergencia; no excluye palabras genéricas.
**Generación 2** (`Ideas/explorador.md`): 30 ideas, 21 enfoques; 11 muertas por el juez de solidez (la "hipótesis de
ventana" sobre árboles es falsa: el árbol crece a lo largo de la órbita de 2^k − 1). La cuña KL–subidas reduce la
divergencia a contar excursiones (exponente medido 2 − B), y se traba exactamente donde el conteo 2-ádico deja de ver
enteros (más allá de ~log₂ x pasos). Sólidas: exponente diofántico ≤ log₂3 (c1), Rhin cierra τ/σ (i2).

