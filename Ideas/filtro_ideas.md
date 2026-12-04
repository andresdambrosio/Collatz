# Idea: un filtro automático de ideas (dirección 3)

**Estado:** herramienta hecha; triage de 47 ideas; 2 sobreviven, las dos débiles
**Frente:** ambos
**Código:** `scripts/idea_filter/` (`python3 -m scripts.idea_filter`, menos de 1 s)

## La idea en una línea

Las pruebas grandes por computadora (cuatro colores, Kepler, BB(5)) no buscan la idea buena a mano. Generan muchas
combinaciones y las pasan por un juez que descarta las que fallan. Acá el juez son los **adversarios** que juntamos en
15 rondas: objetos concretos donde toda idea que funcione para Collatz tiene que comportarse bien. El filtro no
encuentra pruebas. Lo que hace es descartar rápido y con un testigo concreto, para que el tiempo humano vaya a lo que
sobrevive.

**Advertencia (importa):** el filtro es **necesario, no suficiente**. Una reformulación de la conjetura ("la excursión
máxima es finita", "la parada total es ≤ C log n") pasa todas las pruebas computables porque es verdadera hasta donde
se sabe, no porque traiga un método. Por eso el veredicto final de cada idea lleva también un juicio a mano.

## Los criterios y sus fuentes

Una prueba viable tiene que:

| | criterio | adversario que lo pone a prueba | fuente |
|---|---|---|---|
| F1 | usar el 3 en particular | ciclos de 5x+1 (Syracuse: 13→33→83→13, 17→43→27→17, y el de 1→3→1; **verificado** en `sistemas.ciclos_enteros`) y la órbita de 7, que crece (~0,32 bits por paso impar en 400 pasos; que diverja es **heurístico**) | LAB.md "Dos hechos"; Forge `divergent_dose_density` |
| F2 | usar el tamaño real o el signo, no sólo restos o promedios | ciclos −1, −5, −17; sombras positivas n ≡ −1, −5, −17 (mod 2^K) con K = 20, 40, 64; ciclos espurios de C_2 (mín. 3, 15, 111, 535) y C_4 (mín. 47) | rondas 6, 8, 10, 11, 13; rStation collatz_32 Cor. C |
| F3 | hablar de **toda** órbita, no de casi todas | las sombras y los puntos mixtos (densidad 0) contra una muestra al azar | Tao 2019; ronda 9 (`collatz_iff_density_one`, con M2 como hipótesis) |
| F4 | usar caminos de largo no acotado | puntos mixtos n ≡ −1 (2^(R+1)), n ≡ 0 (3^(R+1)), R = 2…40 | **P**: `Mixed.ball_ge`, `Mixed.no_bounded_descent` (`Collatz/MixedPoint.lean`) |
| F5 | no depender de un potencial por clases de restos ni de una resonancia exacta | (declarativo) | Kohl 2008; ronda 10 (`two_base_exact.py`: déficit de 1 bit por paso impar); prior art §2 |
| F6 | para ciclos, usar que x_min = S/(2^A − 3^k) es **entero**, de forma no local | 26 ciclos de 3x+d (d ≤ 31) y 200 ciclos racionales positivos armados desde palabras al azar | Böhm–Sontacchi; barrera de Dirichlet (`syracuse_cycle_length_ge_15601_farey`, prior art §1); ronda 15 (S mod p uniforme) |
| F7 | para divergencia: si no usa la integralidad, probaría lo mismo para todo 3x+d | semillas de 3x+5, 3x+7, 3x+11 (aviso, no descarte) | ronda 15, Observación 3 |

Un hecho que el filtro usa y conviene tener a mano: **toda palabra de paridades periódica con 2^A > 3^k es el ciclo de
un racional positivo** (x = S/D, con S > 0 y D > 0, denominador impar). Ese racional es un ciclo entero de 3x + D. Por eso
una prueba de exclusión de ciclos que no mire la integralidad y sea correcta no puede excluir **ninguna** palabra. F6 no
es un consejo: es un teorema de una línea.

Tipos de objeto (`adversarios.py`):
- **verdad**: enteros positivos de 3x+1 (sombras, puntos mixtos). Si la idea afirma P(n) para todo n > 0 y P falla
  en uno, queda **refutada**, con el contraejemplo.
- **contra**: ciclos u órbitas que crecen en sistemas parientes. Si P vale en todo el objeto, P no lo excluye, y la
  implicación "P ⇒ conclusión" tiene que usar el ingrediente que lo separa. Si P falla en el objeto, la *prueba* de P
  tiene que usar ese ingrediente.
- **muestra**: enteros al azar (≤ 2^12 y ≤ 2^40), para detectar F3.

Los ingredientes que una idea puede declarar son `tres`, `signo`, `tamano`, `integralidad` y `largo_no_acotado`. A eso
se suma si es `por_clases`, si necesita una `resonancia` o si tiene un `radio` acotado. El filtro cruza lo declarado con
lo que exige cada adversario.

## Cómo usarlo

```python
from scripts.idea_filter import Candidata, correr, informe

def P(sis, n):          # sis: Sistema (paso, tamano, residuo, a, d); n: estado entero
    ...                 # True / False / None (sin decidir)

c = Candidata("mi idea", "qué afirma", 'orbita', {'ciclos', 'divergencia'},
              {'tres', 'tamano'}, P, radio=None, por_clases=False)
print(informe(c, correr(c)))
```

- Tipo `'orbita'`: P(sis, n) es "la propiedad vale en n". Tiene que leer `sis.paso`, `sis.tamano(n)` (valor real del
  punto de 3x+1 que representa n: m/d en 3x+d) y `sis.residuo(n, M)` (clase 2-ádica de ese punto). Así la misma P corre
  sin cambios sobre 5x+1, negativos, 3x+d y C_k.
- Tipo `'ciclo'`: E(sis, ciclo) → True si la idea dice "este ciclo no puede existir". Se corre sobre ciclos que
  **existen**, y si excluye alguno sin declarar el ingrediente que lo separa, es insostenible.
- `python3 -m scripts.idea_filter adversarios` lista los objetos; `ejemplos` y `triage` corren las candidatas de abajo.

## Ejemplos resueltos: el filtro atrapa lo que ya sabíamos

(`ejemplos.py`; salida completa con `python3 -m scripts.idea_filter ejemplos`.)

| idea ya muerta | criterios que marca | testigo |
|---|---|---|
| descenso de radio acotado B = 30 (rondas 1, 11 C, 12) | F1, F2, F3, F4, F6, refutada | sombra 244318207 ≡ −1 (2^20); punto mixto 110079 (R = 5); 31 y 27 en la muestra |
| potencial log₂x + 0,5·(tira final de unos) (rondas 10, 11 A) | F1–F6, refutada | falla en 106/300 al azar; sombras; punto mixto 135 (R = 2); Kohl |
| "visitar {3} mod 4" (Forced.lean) como ruta (ronda 15) | F1, F2 | vale en los ciclos −1, −5, −17, en los de 5x+1 y en los de C_2/C_4: no los excluye; sí distingue el ciclo 1/5 → 4/5 → 2/5 (requiere integralidad, como dice la ronda 15) |
| ciclos por tamaño (sándwich A/k) | F6 | excluye 0/200 ciclos racionales: es una identidad (barrera de Dirichlet) |
| "k ≥ 15 601" leído como sólo tamaño | F6, insostenible | excluiría los 26 ciclos de 3x+d y las 200 palabras al azar, que existen |
| `cycle_period_ge_15601` bien leído (x_min entero) | ninguno | correcto, pero no dice nada de ciclos largos: el filtro no mide potencia |

El último renglón muestra los dos límites del filtro: deja pasar lo correcto aunque sea débil, y exige que la
integralidad aparezca *en el cálculo*, no sólo en la declaración.

## Triage: 47 ideas

Marcas: ✓ pasa, ✗ falla, ~ depende de cómo se complete, · no aplica. "Corrida" quiere decir que pasó por el código (`triage.py`).
Los veredictos posibles son descartar, ya intentada (con la ronda) o sobrevive.

### A. Ciclos

**A1. Baker + fracciones continuas (cota de largo).** Cotas inferiores de |A log 2 − k log 3| más "todo n < V llega a 1".
Es lo que da `cycle_period_ge_15601` y Eliahou/Hercher. F6 ✗ por el lado del tamaño: la barrera de Dirichlet dice que
ninguna cota de |2^A − 3^k| excluye ciclos de todo largo, y la integralidad entra sólo por la verificación hasta V.
**Ya intentada** (CycleBound, prior art §1).

**A2. m-ciclos para todo m (Steiner, Simons–de Weger, Hercher).** Usa la integralidad y es específica de 3 (F1 ✓, F6 ✓),
pero la forma lineal tiene m términos y Baker se degrada con m: F4 ✗ (cantidad de picos acotada). **Ya intentada**
(ronda 4; Hercher m ≤ 91).

**A3. Palabras de Christoffel / sturmianas.** La idea sería: la palabra de un ciclo con x_min grande tendría que ser
balanceada, y las balanceadas las cubre Steiner. *Corrida (T01):* excluye 184/200 ciclos racionales positivos que
existen, 21 de los 26 ciclos de 3x+d y el ciclo de −17. "Ciclo ⇒ balanceada" es falso sin integralidad (F6 ✗, F2 ✗).
Y con integralidad, demostrarlo ya es el problema de ciclos. **Descartar.**

**A4. abc, Pillai, Lang–Waldschmidt.** Mejoran la cota de |2^A − 3^k|. Es sólo tamaño: F6 ✗ (Dirichlet). abc aplicado a
3^k + D = 2^A da menos que Baker. **Descartar** (prior art §1).

**A5. Ecuaciones de S-unidades / teorema del subespacio.** x·D = Σ 3^{k−i} 2^{aᵢ} es una ecuación de S-unidades con
k + 2 términos. La finitud vale con cantidad de términos fija: F4 ✗ (como A2, pero peor, sin cotas efectivas).
**Descartar** (callejón de Chang).

**A6. Suma-producto / sumas exponenciales (Bourgain) sobre S mod D.** Da equidistribución de S mod D: F3 ✗
(distribucional) y F6 ✗. La ronda 15 midió que S mod p es casi uniforme y que el residuo 0 está sobrerrepresentado por
los ciclos de 3x + D/p. **Descartar.**

**A7. Littlewood–Offord (Tao 2011).** Igual que A6: no puede excluir el residuo 0. **Ya intentada** (rondas 1, 15).

**A8. Obstrucción de logaritmo discreto (Chang).** Más débil que los m-ciclos. **Ya intentada** (ronda 4).

**A9. LLL / reducción de retículos con muchos picos.** Necesita dimensión acotada: F4 ✗. **Descartar.**

**A10. Integralidad palabra por palabra (búsqueda SAT o "cube and conquer").** Para cada palabra, chequear que D ∤ S.
*Corrida (T05):* es correcta (excluye 198/200 palabras al azar, todas no enteras; las otras 2 son el ciclo trivial). Pero
hay del orden de 2^A palabras por largo: no es un argumento uniforme, y F4 ✗ en la práctica. **Descartar** como vía
(sirve para cotas, que es lo que ya hace CycleBound).

**A11. Levantar 2 a una variable: D(X) = X^A − 3^k contra S(X) en ℤ[X].** En ℤ[X] nunca hay divisibilidad (grado), así que
no se transfiere nada a X = 2. Evaluar en otras bases no tiene relación con la integralidad en X = 2. F6 ~ sin mecanismo.
**Descartar.**

**A12. Valuaciones 2- y 3-ádicas de S, Baker p-ádico (Yu).** Es información local: F6 ✗ (la ronda 15 lo vio para primos
de D) y además con cantidad de términos acotada (F4 ✗). **Descartar.**

**A13. Bloques paradójicos de Rozier–Terracol.** Un bloque de largo k con j impares es paradójico si 3^j < 2^k pero
T^k(n) ≥ n. Un ciclo positivo de período k daría uno en cada múltiplo de k, así que "no hay paradójicos largos" implica
"no hay ciclos". *Corrida (T02):* pasa F1–F7. Es específico de 3 (los tipos (j,k) son medianteras de los convergentes de
log₂3), usa tamaño, signo (los ciclos negativos no son paradójicos en los múltiplos del período) e integralidad (todo ciclo
de 3x+d es paradójico). **Sobrevive** (ver abajo).

**A14. Función zeta dinámica de los ciclos (Artin–Mazur, Ruelle).** Las trazas del operador de transferencia en ℤ₂ cuentan
**todos** los puntos periódicos 2-ádicos: hay 2^A de período A, porque el mapa es conjugado al shift. Ahí entran los
racionales y los negativos. F2 ✗, F6 ✗. **Descartar.**

### B. Divergencia

**B1. Rigidez de medidas / equidistribución de una órbita.** F3 ✗ (habla de medidas) y además el mapa no es acción de grupo.
**Ya intentada** (ronda 1, idea 5; Chang #4).

**B2. Cociclo de tamaño sobre ℤ₂ (producto torcido con log(3 + 1/x) − log 2; recurrencia de Atkinson–Schmidt).** Da
resultados para casi todo punto: F3 ✗. Tampoco usa la integralidad (F7). **Descartar.**

**B3. Grandes desvíos por ventanas.** Una órbita divergente tiene densidad de impares ≥ log₃2. Se intentaría probar que
ninguna ventana larga la alcanza. *Corrida (T07):* refutada (152/300 enteros al azar tienen una ventana de 48 pasos con
densidad ≥ log₃2, y las sombras de −1 son todas impares). La restricción es asintótica, y ninguna versión a escala finita
es verdadera. F2 ✗, F3 ✗, F4 ✗. **Descartar.**

**B4. Operadores de transferencia con pesos de tamaño (series de Dirichlet del árbol, gap espectral).** Un gap espectral
da equidistribución, no órbitas individuales: F3 ✗. **Descartar** (Chang, "espectral").

**B5. Martingalas / Borel–Cantelli.** F3 ✗. **Descartar** (Chang).

**B6. Flatto–Lagarias–Pollington (mapa de Mahler).** El levantamiento existe pero no hay ventana que violar. **Ya intentada**
(ronda 14).

**B7. Numeración en base racional (Akiyama–Frougny–Sakarovitch).** Los teoremas "para toda órbita" son combinatoria de
palabras que vale para todo p/q. F1 ✗ (collatz_66 Teorema B vale para 5x ± 1). **Ya intentada** (rondas 8 y 14).

**B8. Excursión futura acotada (≤ n³).** *Corrida (T04):* pasa todo, porque es la mitad de la conjetura dicha de otra
forma. **Ya intentada** (ronda 11 A: el ingrediente mínimo).

**B9. Complejidad de Kolmogorov / información.** La palabra de paridades de un entero tiene complejidad ≈ log n, pero
también la tienen las de los racionales y los negativos (son computables). F2 ✗, F7 ✗. **Descartar.**

**B10. Cifras iniciales de una órbita (collatz_203, collatz_66).** F1 ✗. **Ya intentada** (ronda 8).

**B11. Acarreos truncados C_k (cabeza de la órbita).** **Ya intentada** (rondas 6 y 13). El colapso de la cabeza no existe en ℤ.

**B12. Potenciales en dos bases.** Las sombras 6^K m − 1 se ven quietas en las dos bases: F2 ✗. **Ya intentada** (ronda 10).

### C. Ambos frentes: potenciales, certificados, reformulaciones

**C1. Descenso de radio acotado.** F4 ✗ (teorema en Lean). **Ya intentada** (rondas 11 C y 12; ejemplo resuelto 1).

**C2. Potencial por clases de restos.** F5 ✗ (Kohl). **Ya intentada** (ronda 10; ejemplo resuelto 2).

**C3. Potencial "aprendido" (regresión o red sobre rasgos de la escritura binaria) verificado con SMT.** *Corrida (T06):*
el mejor de una grilla (log₂x + 0,5·popcount de los 16 bits bajos + 0,75·tira de unos) falla en 23/300 al azar, en las
sombras y en el punto mixto de R = 20. Con rasgos locales, F2 ✗ y F5 ✗. Con rasgos globales, termina siendo la excursión
(B8). **Descartar.**

**C4. Interpretaciones matriciales / SRS de Yolcu–Aaronson–Heule con SAT.** Barrera de Nashida y las de rStation.
**Ya intentada** (rondas 3 y 8).

**C5. Certificados tipo WFAR (autómatas con pesos y marcadores de fin), calibrados con controles resueltos.** Es el único
decisor no regular de BB(5). Ve las dos puntas del número, así que ve el largo (tamaño ✓). Trabaja sobre palabras
**finitas**, así que usa implícitamente el signo y la integralidad (−1 y los racionales tienen escritura binaria
infinita). No tiene radio acotado (F4 ✓). F5 ~: si el certificado termina siendo un potencial que baja paso a paso, la
ronda 10 ya midió el déficit de 1 bit. F1 ~: no se sabe si distingue 5x+1. **Sobrevive, débil** (ver abajo).

**C6. Criba de Terras con módulo creciente.** El bypass de Mersenne (2^L − 1 sobrevive a profundidad L − 1): F3 ✗, F4 ✗.
**Ya intentada** (ronda 1; CycleBound la usa para cotas).

**C7. Parada total ≤ C log n.** *Corrida (T03):* pasa todo con C = 20 (el máximo medido es 14,7, en n = 27). Es un
enunciado **más fuerte** que la conjetura, sin método: el filtro no lo puede ver. **Descartar** (reformulación).

**C8. Inducción no dirigida con radio creciente R(n) = c·log n.** Esquiva F4, pero queda en C7: es "todo n baja en
O(log n) pasos". **Descartar.**

**C9. Punto mixto + Baker en dos niveles.** Lejos de los puntos mixtos, radio acotado. Cerca, un argumento diofántico.
Pero las familias "cerca de un punto periódico negativo" son infinitas (−1, −5, −17 y los racionales −19/11, −65/49, …,
ronda 11 A): F2 ✗ con cualquier lista finita, y sin lista se vuelve C8. **Descartar.**

**C10. Concentración–compacidad / elemento crítico (estilo Kenig–Merle).** Los límites de contraejemplos viven en ℤ₂ y
pierden positividad e integralidad: F2 ✗, F6 ✗. **Descartar** (Chang, "compacidad en ℤ₂").

**C11. Teoría de modelos, o-minimalidad, definibilidad, independencia.** La relación de transición no es definible en
Büchi (Dhiman–Pandey). La familia generalizada es indecidible (Conway, Kurtz–Simon: `conway_undecidable`,
`allReachOne_not_re` en Lean). Esto confirma F1 (no hay método uniforme), pero no da una herramienta. **Descartar.**

**C12. Análisis complejo (Berg–Meinardus, Opfer, dinámica holomorfa).** **Ya intentada** (rondas 7 y 11 B).

**C13. Árbol de predecesores y densidades (Krasikov–Lagarias, M2, amplificación de Tao).** F3 ✗, con la brecha exponencial
medida. **Ya intentada** (rondas 1 y 9).

**C14. Promedios sobre la familia 3x+a.** F3 ✗ (el caso a = 1 se diluye). **Ya intentada** (ronda 11 D).

**C15. Pares de propiedades incompatibles (anfitrión).** **Ya intentada** (ronda 15).

**C16. Certificados de deriva por clases forzadas (rStation collatz_32, `Forced.lean`) refinados.** Barrera de signo
(Corolario C): F2 ✗. **Ya intentada** (rondas 8 y 15; ejemplo resuelto 3).

**C17. Sumas de dígitos s₂, s₃ a lo largo de la órbita (Drmota–Spiegelhofer, Mauduit–Rivat) y Senge–Straus.** Lo
distribucional es F3 ✗. Lo puntual (Senge–Straus/Stewart) controla ~log log n bloques, y un ciclo necesita ~0,63k:
F4 ✗. **Descartar.**

**C18. Dígitos ternarios de 2^n (Erdős) como problema de entrenamiento.** **Ya intentada** (ronda 5): necesita
normalidad de log₃2.

**C19. Rigidez ×2×3 (Furstenberg, Host, Rudolph–Johnson).** Necesita dos acciones que conmutan. **Ya intentada** (ronda 1).

**C20. Conjugación 2-ádica + periodicidad de Lagarias.** Es una reformulación. **Ya intentada** (ronda 1, idea 3).

**C21. Deformar desde 𝔽₂[x] (Hicks–Mullen–Yucas–Zavislak).** **Ya intentada** (ronda 6).

### Tabla resumen

| # | idea | F1 | F2 | F3 | F4 | F5 | F6 | F7 | veredicto |
|---|---|---|---|---|---|---|---|---|---|
| A1 | Baker + fracciones continuas | ✓ | ✓ | ✓ | ✓ | ✓ | ✗ | · | ya intentada (CycleBound) |
| A2 | m-ciclos para todo m | ✓ | ✓ | ✓ | ✗ | ✓ | ✓ | · | ya intentada (r4) |
| A3 | Christoffel (T01, corrida) | ✓ | ✗ | ✓ | ~ | ✓ | ✗ | · | descartar |
| A4 | abc / Pillai / L–W | ✓ | ✓ | ✓ | ✓ | ✓ | ✗ | · | descartar |
| A5 | S-unidades / subespacio | ✓ | ✓ | ✓ | ✗ | ✓ | ~ | · | descartar |
| A6 | suma-producto sobre S mod D | ✓ | ~ | ✗ | ✓ | ✓ | ✗ | · | descartar |
| A7 | Littlewood–Offord | ✓ | ~ | ✗ | ✓ | ✓ | ✗ | · | ya intentada (r1, r15) |
| A8 | log discreto (Chang) | ✓ | ✓ | ✓ | ✗ | ✓ | ✓ | · | ya intentada (r4) |
| A9 | LLL muchos picos | ✓ | ✓ | ✓ | ✗ | ✓ | ✓ | · | descartar |
| A10 | integralidad por palabra (T05, corrida) | ✓ | ✓ | ✓ | ✗ | ✓ | ✓ | · | descartar (tautología por palabra) |
| A11 | levantar 2 → X | ✓ | ~ | ✓ | ✓ | ✓ | ~ | · | descartar (sin mecanismo) |
| A12 | Baker p-ádico / valuaciones | ✓ | ✓ | ✓ | ✗ | ✓ | ✗ | · | descartar |
| A13 | paradójicos R–T (T02, corrida) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | · | **sobrevive** |
| A14 | zeta dinámica | ~ | ✗ | ✓ | ✓ | ✓ | ✗ | · | descartar |
| B1 | rigidez / equidistribución | ✓ | ~ | ✗ | ✓ | ✓ | · | ✗ | ya intentada (r1) |
| B2 | cociclo de tamaño en ℤ₂ | ✓ | ✓ | ✗ | ✓ | ✓ | · | ✗ | descartar |
| B3 | grandes desvíos por ventanas (T07, corrida) | ✓ | ✗ | ✗ | ✗ | ✓ | · | ✗ | descartar (refutada) |
| B4 | transferencia con pesos | ✓ | ✓ | ✗ | ✓ | ✓ | · | ✗ | descartar |
| B5 | martingalas | ✓ | ✓ | ✗ | ✓ | ✓ | · | ✗ | descartar |
| B6 | FLP / Mahler | ~ | ✓ | ✓ | ✓ | ✓ | · | ✗ | ya intentada (r14) |
| B7 | base racional (AFS) | ✗ | ✓ | ✓ | ✓ | ✓ | · | ✗ | ya intentada (r8, r14) |
| B8 | excursión acotada (T04, corrida) | ✓ | ✓ | ✓ | ✓ | ✓ | · | ~ | ya intentada (r11 A; reformulación) |
| B9 | Kolmogorov | ✗ | ✗ | ✓ | ✓ | ✓ | · | ✗ | descartar |
| B10 | cifras iniciales | ✗ | ✓ | ✓ | ✓ | ✓ | · | ✗ | ya intentada (r8) |
| B11 | acarreos C_k | ✓ | ✓ | ✓ | ✓ | ~ | · | ✗ | ya intentada (r6, r13) |
| B12 | dos bases | ✓ | ✗ | ✓ | ✓ | ✗ | · | ✗ | ya intentada (r10) |
| C1 | radio acotado (ejemplo 1) | ✗ | ✗ | ✗ | ✗ | ✓ | ✗ | ✗ | ya intentada (r11 C, r12) |
| C2 | potencial por clases (ejemplo 2) | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | ya intentada (r10) |
| C3 | potencial aprendido (T06, corrida) | ✓ | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | descartar (refutada) |
| C4 | interpretaciones matriciales / SAT | ✗ | ✗ | ✓ | ✓ | ✗ | ~ | ~ | ya intentada (r3, r8) |
| C5 | WFAR + controles | ~ | ✓ | ✓ | ✓ | ~ | ✓ | ✓ | **sobrevive (débil)** |
| C6 | criba de Terras creciente | ✓ | ✓ | ✗ | ✗ | ✗ | ✓ | · | ya intentada (r1) |
| C7 | parada ≤ C log n (T03, corrida) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | descartar (reformulación) |
| C8 | radio creciente c·log n | ✓ | ✓ | ✓ | ✓ | ✓ | ~ | ~ | descartar (= C7) |
| C9 | mixto + Baker | ✓ | ✗ | ✓ | ~ | ✓ | ~ | ✗ | descartar |
| C10 | elemento crítico | ~ | ✗ | ✓ | ✓ | ✓ | ✗ | ✗ | descartar |
| C11 | modelos / definibilidad | · | · | · | · | · | · | · | descartar (sin herramienta) |
| C12 | análisis complejo | ✗ | ~ | ✓ | ✓ | ✓ | ✗ | ✗ | ya intentada (r7, r11 B) |
| C13 | árbol / densidades / Tao | ✓ | ✓ | ✗ | ✓ | ✓ | ✗ | ✗ | ya intentada (r1, r9) |
| C14 | promedios en 3x+a | ✓ | ✓ | ✗ | ✓ | ✓ | ✗ | ✗ | ya intentada (r11 D) |
| C15 | anfitrión | ✓ | ✓ | ✓ | ✓ | ✓ | ✗ | ✗ | ya intentada (r15) |
| C16 | deriva por clases forzadas | ✓ | ✗ | ✓ | ✓ | ✗ | ✓ | ✗ | ya intentada (r8, r15) |
| C17 | sumas de dígitos / Senge–Straus | ✓ | ✓ | ✗ | ✗ | ✓ | ✗ | ✗ | descartar |
| C18 | Erdős 2^n en base 3 | · | · | · | · | · | · | · | ya intentada (r5) |
| C19 | ×2×3 | ✓ | ✗ | ✗ | ✓ | ✓ | · | ✗ | ya intentada (r1) |
| C20 | conjugación 2-ádica | ✗ | ✗ | ✓ | ✓ | ✓ | ✗ | ✗ | ya intentada (r1) |
| C21 | deformación desde 𝔽₂[x] | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✗ | ya intentada (r6) |

Recuento: **47 ideas** (14 de ciclos, 12 de divergencia, 21 de ambos frentes):
- **21 descartadas**: 18 por algún criterio, más A10 (tautología por palabra), C7 (reformulación más fuerte) y C11 (sin
  herramienta);
- **24 ya intentadas** en el laboratorio (B8 es además una reformulación);
- **2 sobrevivientes**, las dos débiles.

De las 7 corridas por el código (T01–T07), 2 quedan refutadas con contraejemplo (B3, C3) y 1 es insostenible (A3
excluye ciclos que existen). Las otras 4 pasan el filtro: A13, A10 (tautología) y las reformulaciones C7 y B8.

## Sobrevivientes, ordenadas

### 1. Bloques paradójicos (A13): son sombras enteras *por debajo* de ciclos racionales positivos

**Observación** (elemental, derivada acá; probablemente implícita en Rozier–Terracol y en el "coeficiente de parada" de
Terras): sea w la palabra de los primeros k pasos de n, con j impares, y sea x_w = s/(2^k − 3^j) el punto periódico racional
de w. Como T^k(n) = (3^j n + s)/2^k,

> el bloque es paradójico (3^j < 2^k y T^k(n) ≥ n) **sii n ≤ x_w y n ≡ x_w (mod 2^k)**.

O sea: un bloque paradójico es un entero positivo 2-ádicamente k-cerca de un ciclo racional positivo **y menor que él**.
Son las sombras de los adversarios F6. "No hay paradójicos de largo k" quiere decir que ningún ciclo racional positivo de
período k tiene sombras enteras por debajo. Un ciclo entero sería su propia sombra (n = x_w). Es exactamente la frontera
integralidad contra palabras con k grande que la ronda 15 dejó como único par vivo, ahora con una desigualdad de tamaño
adentro.

**Primer experimento (hecho, chico).** Enumeración exacta con esa caracterización, para toda palabra de largo k ≤ 24:
el único tipo con paradójicos es (j,k) = (5,8), con 5 enteros (7, 9, 18, 19, 25). Coincide con la fuerza bruta. La fuerza
bruta hasta 3·10⁵ encuentra los tipos (5,8), (17,27), (29,46), (34,54), (41,65), (46,73) y (58,92). Todos tienen k/j justo
por encima de log₂3 (convergentes y medianteras: 8/5, 27/17, 46/29, 65/41, 73/46). Tiempo: 53 s. Script de prueba
en el scratchpad, no en el repo.
**Siguiente paso barato:** extender la enumeración exacta a los tipos (17,27), (29,46), (41,65), (65,103)
con ramificación y poda (cortar cuando la cota superior de x_w quede debajo del menor residuo posible), y ajustar el conteo
contra D = 2^k − 3^j y C(k,j). La pregunta es si sale una desigualdad limpia "paradójico ⇒ D < f(k)" y si se puede probar
para palabras con muchos picos (donde Baker no alcanza).
**Resultado (ronda 17, `Ideas/paradojicos.md`): cerrada.** Sándwich por bloques en Lean; clasificación completa para
j ≤ 970 (los 593, casi todos sobre la órbita de 27); la finitud no aporta mecanismo nuevo.
**Riesgo honesto:** "no hay paradójicos largos" implica "no hay ciclos", así que es por lo menos tan difícil como los
ciclos. Su valor es dar un enunciado con tamaño e integralidad juntos que se puede atacar por inducción en k. No es una vía
que ya se vea abierta.

### 2. Certificados con marcadores de fin (C5), calibrados con problemas resueltos

Sobrevive sólo como **prueba del método**, no como vía. Los autómatas con pesos que leen la palabra entera con
marcadores de fin ven el largo (tamaño) y trabajan sobre escrituras finitas (signo e integralidad implícitos). Ninguno de
los adversarios computables los descarta en principio.
**Primer experimento:** correr la máquina exacta de la ronda 10 (`scripts/two_base_exact.py`, LP sobre transductores)
con el mapa C_0 = 𝔽₂[x] (resuelto: el grado es una función de Lyapunov) y con la variante de Farkas. Si la clase no
certifica esos controles, es débil en principio y se cierra. Si los certifica, hay que ver qué rasgo del certificado usa la
resonancia o la falta de acarreos (F5) y si tiene análogo para C_2 (que ya sabemos que no tiene potencial local).
**Riesgo:** la ronda 10 ya mostró que, leyendo el número entero, el mejor potencial que baja paso a paso es el largo en
bits, con déficit exacto de 1 bit por paso impar. Lo único nuevo sería un certificado amortizado (que no baje en cada paso).

### Lo que no sobrevivió pero conviene recordar
- F6 es un teorema de una línea: sin integralidad no se excluye ningún ciclo. La versión computable (T05) muestra que
  "chequear la integralidad" palabra por palabra es correcto pero no es un argumento.
- Las reformulaciones fuertes (C7, B8) pasan cualquier filtro. Para descartarlas hace falta preguntar *de dónde sale la
  prueba de P*, y eso el código no lo puede hacer.
- Antihydra (BB(6)) como banco de prueba: una herramienta que no dice nada de esa única órbita de ⌊3n/2⌋ no va a decir
  nada de Collatz. Sería un octavo criterio (heurístico). No lo codifiqué porque no hay un enunciado que chequear: es una
  pregunta abierta de paridad.

## Archivos
- `scripts/idea_filter/sistemas.py`: mapas (afines acelerados sobre ℤ, C_k), ciclos, ciclo racional de una palabra,
  palabras balanceadas.
- `scripts/idea_filter/adversarios.py`: los objetos (a)–(e) y las muestras.
- `scripts/idea_filter/filtro.py`: `Candidata`, `correr`, `informe`; criterios F1–F7 y sus fuentes.
- `scripts/idea_filter/ejemplos.py`: seis ideas ya muertas codificadas.
- `scripts/idea_filter/triage.py`: las siete ideas del triage que se pueden correr (T01–T07).
