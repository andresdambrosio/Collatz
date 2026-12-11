# Plan de trabajo: Collatz

**Objetivo:** demostrar `collatz_conjecture` en Lean sin `sorry`.
**Realismo:** es un problema abierto. Cada fase deja resultados verificados que valen por sí mismos,
aunque la prueba completa no llegue.

## Principios
1. **Lean es el juez.** Nada está "probado" hasta compilar sin `sorry` y pasar `scripts/Axioms.lean`.
2. **Calcular antes de formalizar.** Cada lema candidato se prueba primero con Python en millones de casos.
3. **Filtro de barreras.** Toda idea debe responder:
   - ¿Falla para 5n+1? (debe fallar: 5n+1 tiene ciclos no triviales)
   - ¿Usa que n > 0? (debe usarlo: con negativos hay ciclos −1, −5, −17)
   - ¿Es solo un argumento mod 2^k? (no alcanza: la clase −1 mod 2^k no baja en k pasos)
   - ¿Es solo probabilística? (da "casi todos", no "todos")
   - ¿Usa algo específico de 3n+1? (Conway: no hay método general)
4. **Los fracasos se registran** con su causa precisa en `Ideas/`.

## Fases

### Fase 0 — Infraestructura ✅ (excepto MCP)
- [x] Proyecto Lake + Mathlib, resultados parciales en `Collatz/Basic.lean`
- [ ] Conectar `lean-lsp-mcp` (el usuario ejecuta el comando)

### Fase 1 — Fundamentos en Lean ✅ (importados de CollatzForge, 2026-11-20)
- [x] Reducción `collatz_iff`: Collatz ⟺ sin ciclos no triviales ∧ sin órbitas divergentes
- [x] Puente `Collatz/Bridge.lean`: las definiciones de este proyecto coinciden con las de
      `Collatz.Forge` (`collatz_iff_forge`, `noNontrivialCycles_iff_forge`, `noDivergentOrbits_iff_forge`)
- [x] Mapa acelerado y Syracuse (`Forge/Invariants/IsPeriodicIffT.lean`, `SyracuseCycles.lean`)
- [x] Lema de Terras (`Forge/Invariants/Terras.lean`)
- [x] Ecuación de ciclos (`Forge/Invariants/SyracuseCycleEquation.lean`)

### Fase 2 — Mapa de traducciones
- [ ] Búsqueda bibliográfica que verifique y complete `Ideas/traducciones.md`
- [ ] Para cada traducción: invariante que detecta, si distingue 3 de 5, hasta dónde llegó, por qué se trabó

### Fase 3 — Frente ciclos (`no_nontrivial_cycles`)
- [x] Cota inferior del mínimo de un ciclo a partir de verificación computacional
- [x] **Incondicional:** todo ciclo no trivial tiene ≥ 2301 pasos impares
      (`Collatz.k12_syracuse_cycle_length_ge`); en el lenguaje de este proyecto,
      período ≥ 2301 (`cycle_period_ge`, `Bridge.lean`)
- [x] Bajo `VerifiedBelow 2^71` (Barina, hipótesis explícita): ≥ 72 057 431 991 pasos impares
      (`Collatz.hercher_lower_bound`)
- [x] Ciclos de un pico (Steiner) en Lean: con Rhin (`Steiner.no_one_cycle`) y, sin umbral, con Laurent 2008 (`Collatz.Laurent.no_one_cycle`)
- [ ] Explorar hasta dónde llegan cotas sobre |2^K − 3^L|

### Fase 4 — Frente reescritura / certificados (ataque principal)
- [x] Sistema `𝒯` de Yolcu–Aaronson–Heule (arXiv 2105.14697, 11 reglas, binario/ternario) en Lean:
      `collatz_iff_terminates : Collatz ↔ SRS.Terminates` (`Collatz/Rewriting.lean`), sobre palabras
      canónicas `▷w◁`; y `collatz_iff_terminatesAll` sobre **todas** las palabras del alfabeto de 7 letras
      (Lema 3.16, `Collatz/Rewriting/AllWords.lean`, con una prueba directa por cortes en los marcadores
      y medidas lexicográficas, sin la *type introduction* del paper).
      Validación numérica previa: `scripts/srs.py`.
- [x] Verificador en Lean: eliminación de reglas por medida + interpretaciones naturales
      (`Rewriting/Natural.lean`) y árticas (`Rewriting/Arctic.lean`), chequeo con `decide +kernel`
- [x] Los 11 subsistemas `𝒯 ∖ {ρ}` terminan (`SRS.termIn_without`, `Rewriting/Subsystems.lean`),
      con los certificados de github.com/emreyolcu/rewriting-collatz (`proofs/collatz-T-NN.log`),
      parseados y re-chequeados por `scripts/certs.py --gen <dir-proofs>`. Sobre palabras canónicas.
- [x] Prior art (`docs/prior_art_rewriting.md`): no encontré verificación formal de estos certificados.
      **Nashida (2026, Lean)** prueba que las matrices naturales/árticas *solas* no eliminan ninguna regla de
      `𝒯` en ninguna dimensión: el "paso real" por esa vía está bloqueado. También tiene en Lean versiones
      más fuertes de las clases mod 8 de YAH.
- [x] Farkas: `ℱ` termina (`SRS.Farkas.termF_all`, certificado ártico 5×5 sobre `ℱ^rev`) y de ahí
      `farkas_convergent` (Teorema 4.2 de YAH). Se corrigió un hueco del argumento de §4.2 (`Shape` + chequeo finito).
- [ ] (descartado por ahora) clases mod 4/mod 8 de §4.5: Nashida ya tiene resultados más fuertes en Lean
- [ ] Si se vuelve a `SN({ρ}/𝒯)`: sólo con técnicas fuera de la barrera de Nashida
- [x] Vecinos `t◁ → e◁` (`e = 1`: 3x−1, `e = 0`: 3x−3) como filtro de técnicas: en ellos ninguna regla se
      puede eliminar (`SRS.Neighbor.not_relSN_d1/d0`, `Collatz/Rewriting/Neighbors.lean`). Descarta las
      interpretaciones afines de dimensión 1 sobre ℝ≥0 (z3). Ver `Ideas/vecinos_de_T.md`
- [ ] Verificar en Lean los certificados de terminación que encuentre la búsqueda
- [ ] Empujar la frontera: variantes más fuertes que las ya demostradas

- [x] Matrices racionales (fuera de Nashida): sin certificados en `d = 2` con entradas `k/D` chicas
      (`scripts/rational_search.py`). **Frente en pausa desde 2026-11-21.**

### Fase 3b — Ciclos: subir la cota incondicional verificada (frente activo desde 2026-11-21)
Para la cota sólo hace falta que ningún elemento de un ciclo sea `< M`: alcanza con que todo impar `n < M`
**baje por debajo de sí mismo** (más barato que llegar a 1). Con criba mod `2^20` sólo queda el ~2,6 % de los enteros.
Cota según `M` (mínimo `k` con `0 < A − k·log₂3 ≤ k·log₂(1 + 1/(3M))`; coincide con Forge en 6·10⁵ y 2⁷¹):

| M | 6·10⁵ (hoy) | 10⁸ | 10⁹ | 10¹⁰ | 2⁴⁰ |
|---|---|---|---|---|---|
| k ≥ | 2 301 | 15 601 | 47 468 | 190 537 | 10 781 274 |

- [x] Lema en Lean: si todo impar `n < M` desciende, no hay elemento de ciclo `< M`
      (`syracuse_cycle_ge_of_descends`, `cycle_sandwich_of_descends`, `Collatz/CycleBound.lean`)
- [x] Criba de Terras verificada (`symDesc_sound`) y chequeo numérico de los sobrevivientes (`dropsB_sound`)
- [x] **`M = 78·2²⁰ = 81 788 928`, todo en el kernel: todo ciclo no trivial tiene ≥ 15 601 pasos impares**
      (`Collatz.syracuse_cycle_length_ge_15601`; período de `T` ≥ 15 601: `cycle_period_ge_15601`).
      Antes: 2301. Archivos generados por `scripts/gen_cycle_blocks.py` en `Collatz/CycleBound/`
- [x] **Eliahou paramétrico sin tabla** (2026-12-02, `Collatz/Eliahou.lean`): lema de la mediante + certificado de
      Farey + cotas certificadas de `log 2`, `log 3`. Reproduce 15 601 sin la tabla y da, condicional a la verificación
      hasta 2⁷¹ (hipótesis explícita), período ≥ 72 057 431 991 (`cycle_period_ge_of_verified_2_71`). Cualquier `M` nuevo
      es un certificado de cuatro números (`scripts/eliahou_cert.py`).
- [ ] Siguiente salto: `M ≈ 2,9·10⁸` da `k ≥ 47 468` (3,5× más cómputo); `M ≈ 1,5·10⁹` da `79 335`
Es una mejora del resultado *formal*. La literatura llega más lejos con ingredientes adicionales: Hercher (2023)
reporta K ≥ 1,375·10¹¹ con verificación hasta 3·2⁶⁹ (no formal); el argumento de Farey solo da 7,2·10¹⁰.

### Contexto — Indecidibilidad de Conway ✅ (2026-11-25)
- [x] `Conway.conway_undecidable_fixed`: existe una función de Collatz generalizada multiplicativa fija
      (`g(n) = a_{n mod D}·n`, `a_j ∈ ℚ`) cuyo problema "¿alguna iteración de `2^m` es potencia de 2 / vale 1?"
      no es computable; `Conway.conway_undecidable(_one)`: idem con `(D, tabla, n)` como dato.
      Teorema de Conway (1972); lo nuestro es sólo la verificación formal (hay versión en Coq de FRACTRAN).
- [x] Kurtz–Simon (2007), "¿toda órbita llega a 1?" para funciones afines: `Conway.allReachOne_not_re` y
      `Conway.allReachOne_not_core` (ni r.e. ni co-r.e.), `allReachOne_undecidable`, y la reducción genérica
      `ks_reduction` (forma Π₂ `∀x ∃x' ≥ x, F(m,x') = 0` con `F` recursiva primitiva). `Collatz/KurtzSimon.lean`
      + `Conway/Mortal.lean`, `Outer.lean`, `Affine.lean` (2026-11-25).
- [x] Teorema 1 de Kurtz–Simon tal cual: `Conway.allReachOne_iff_total` (`c` total ⟺ toda órbita llega a 1),
      reducción computable desde la totalidad (Π₂-dureza). No formalizado: la clase Π₂ (no está en Mathlib).

### Contexto — Clases forzadas (certificados de deriva) ✅ (2026-11-25)
- [x] `Collatz.Forced.Cert.forced`: corrección de un certificado entero (niveles + potencial `x^M·2^Φ` + pines escalados)
      para "toda órbita que no llega a 1 pasa por `A` mod `2^m`". Versión entera del Teorema A de rStation collatz_32.
- [x] 24 clases verificadas en el kernel (`Collatz/Forced/Certs.lean`): las 10 de YAH mod 4/8, `{6}`, `{12}` mod 16 y la
      "base" nueva de collatz_32 (`{9,15}`, `{11,15}` mod 16, `{27,28}` mod 32, nueve ternas mod 32).
- [x] `Bc_13` de collatz_32 (`forced_Bc13`): 7 mod 8 o las sombras del ciclo de −5 mod 2^13 (7163 nodos; tablas en
      árboles binarios, ~2 min en el kernel). Con g = 14 no hay certificado (como predice el paper).

### Fase 5 — Frente divergencia (`no_divergent_orbits`)
- [x] Retrato de un contraejemplo (Forge): → ∞, densidad de impares ≤ log₂3, aperiódico,
      conjunto fino. Ver `docs/forge/known.md`. Lo que sigue es el muro.
- [ ] Laboratorio de ideas: funciones potencial, árbol inverso, argumentos 2-ádicos, acarreos en binario

### Contexto — Collatz ⟺ casi todos llegan a 1 (ronda 9, 2026-11-26)
- [x] `collatz_iff_density_one` / `collatz_iff_upperDensity_one` (`Collatz/Density.lean`), con la densidad positiva de
      predecesores (M2 de ProofAtlas) como hipótesis explícita `PredDensity`. Reformulación, no avance.
- [x] Versión con densidad logarítmica (la de Tao): `collatz_iff_logDensity_one`. La natural no es nueva (Mazur, blog de Tao, 6/9/2026; ya en Lean en ProofAtlas).
- [x] Lectura de Tao: hace falta excepcional `o(1/N₀)`, Tao da `(log N₀)^{-c}`; brecha exponencial (`Ideas/tao_constante.md`).
- [x] Puente: `M2.predDensity_of_statement` + chequeo de fidelidad dentro de ProofAtlas (`scripts/m2_fidelity/`).

### Contexto — Ronda 10: potenciales en dos bases (2026-11-26) — cerrada
- [x] Test exacto (`scripts/two_base_exact.py`): ventanas binarias + ternarias no mejoran la potencial trivial (déficit
      exactamente 1 bit por paso impar). `−1` es punto fijo 2-ádico y 3-ádico. Ver `Ideas/dos_bases.md`.

### Contexto — Ronda 11: A–D en paralelo (2026-11-26) — cerradas
- [x] A potenciales no locales, B dinámica holomorfa, C inducción reforzada, D familia 3x+a: las cuatro cerradas, con
      causa exacta (ver `Ideas/LAB.md`, ronda 11). Abierta y chica: conjetura C1 de `Ideas/induccion_reforzada.md`.
- [x] **Barrera de Presburger → barrera de radio acotado (ronda 12, 2026-12-01, hecha).** C1 probada; en Lean
      `Collatz/MixedPoint.lean` (`Mixed.ball_ge`, `Mixed.no_bounded_descent`). Cubre las reglas de radio fijo, no todo
      lo definible en Presburger (eso sigue abierto). Texto original: El paso `T` es definible en aritmética de Presburger (sólo suma); la
      iteración no. Los subconjuntos de ℕ definibles en Presburger son los eventualmente periódicos (uniones de clases
      de restos), y las reglas finitas de descenso/conexión de la ronda 11 C son exactamente las expresables ahí.
      Enunciado buscado: "no existe prueba de Collatz por descenso con reglas expresables en Presburger". La parte hacia
      adelante ya está (bombeo sobre las sombras `2^K·m − 1`); la no dirigida depende de C1. Probar C1 y, si cierra,
      formalizar la barrera en Lean. Es un teorema de barrera, no un avance hacia la prueba. (Sugerencia surgida de
      mirar el árbol de teorías de Tegmark, nov. 2026; el resto de sus ramas ya estaba cubierto: ver LAB, rondas 1–11.)

### Contexto — Ronda 13: C_3 por dentro (2026-12-02) — sin atajo
Crecimiento máximo de la cabeza ⌈3t/2⌉ (k = 2, 3), vida máxima ~3,4 L (Collatz: 22,7 L con L = 26), colapso de la
cabeza. Probar "C_3 no diverge" pide la misma pared (cabeza contra paridades). Ver `Ideas/acarreos.md`, ronda 13.
- [x] G(t) ≤ ⌈3t/2⌉ para todo t (ronda 18): subaditividad + G(1) = 2, G(2) = 3 (cálculo exacto). Asistida por computadora, no en Lean

### Contexto — Ronda 16: cuatro direcciones en paralelo (2026-12-02)
- [x] Rigidez de palabras de ciclo (`Ideas/rigidez_ciclos.md`): **no hay**; casi-máximos tienen entropía positiva. Barrera.
- [x] Antihydra como banco de prueba (`Ideas/antihydra.md`): hₙ impar ⟺ {ξ(3/2)ⁿ} ∈ [0,1/2); FLP y parientes no dicen nada; 6 pruebas de aceptación.
- [x] Filtro de ideas (`scripts/idea_filter/`, `Ideas/filtro_ideas.md`): 47 ideas, 2 sobrevivientes débiles.
- [x] Steiner en Lean (`Collatz/Steiner.lean`): sin 1-ciclos, condicional a la cota de Rhin; incondicional para k ≤ 240.
- [x] Sobreviviente 1: bloques paradójicos → ronda 17 (abajo), cerrada
- [x] Sobreviviente 2 (ronda 18, `Ideas/certificados_marcadores.md`): no certifica ni el control 𝔽₂[x]; cerrada como débil
- [x] 2-ciclos (Simons 2005) con `RhinBound`: `Collatz/TwoCycle.lean`, prueba elemental (sin la maquinaria de Simons)
- [x] m-ciclos por tramos (`Ideas/ciclos_por_tramos.md`, `scripts/mcycle_runs_check.py`): todo ciclo tiene ≥ 2 tramos impares de largo O(log K) (con Rhin); criterio en Lean (`RunCycle.criterion`), condicional a Rhin; débil

### Contexto — Ronda 17: bloques paradójicos (2026-12-03) — cerrada
- [x] Sándwich por bloques en Lean (`Collatz/Paradoxical.lean`, `exists_small_of_paradoxical`): un bloque paradójico pasa por un impar < C_{jk} ≈ j/(3δ ln 2)
- [x] Clasificación completa para j ≤ 970 de cualquier largo (`scripts/paradoxical_all.c`, N = 1,4·10⁹): exactamente los 593, n ≤ 4614; 588 pasan por la órbita de 27
- [x] Finitud de paradójicos: entre "no hay ciclos" y "Collatz + tiempos O(log) + excursiones polinomiales". Sin mecanismo nuevo (`Ideas/paradojicos.md`)

### Contexto — Terras en Lean (2026-12-04)
- [x] `TerrasDensity.tendsto_nonDesc` (densidad 0 de los que no descienden) y `collatz_of_all_desc` (todo n > 1 desciende ⇒ Collatz)
- [x] Versión cuantitativa `nonDesc_pow_le`: entre los n < 256^k, a lo sumo 4·250^k no descienden (O(N^0,9957))
- [x] Tipo Korec/Allouche `korec_count`: entre los n < 512^m, a lo sumo 484,3^m no caen a ≤ 2·243^m (≈ n^0,8805) en 9m pasos
- [x] Korec paramétrico `korec_count_gen` + instancia `tendsto_korec_51_100`: casi todo n < 2^{100m} cae a ≤ 2·3^{51m} ≈ n^0,8083
- [x] Korec exacto `tendsto_korec t`: casi todo n < 2^{2tm} cae a ≤ 2·3^{(t+1)m} ≈ n^{(1+1/t) log₄3} (Chernoff de la familia por Bernoulli)
- [ ] Tao (2019): fuera de alcance razonable
- [x] Ciclos ≥ 79 335 (`cycle_period_ge_79335`, descenso < 2^32 con `native_decide`). 
- [x] Ciclos ≥ 190 537 (`cycle_period_ge_190537`, descenso < 2^34, ~3,9 h). Siguiente salto útil: descenso hasta ≈ 9,85·10¹¹ (2^39,84) → 10 781 274, ≈ 57× el cómputo de 2^34 (~9 días de `native_decide`): inviable así (ronda 18)

### Contexto — Ronda 18: la lista de pendientes (2026-12-04)
- [x] Sobreviviente 2: cerrada (`Ideas/certificados_marcadores.md`)
- [x] Barrera de Presburger: ninguna función de rango definible en Presburger (`Collatz/Presburger.lean`, `Ideas/presburger.md`)
- [x] Sin umbral de Rhin: 1- y 2-ciclos con Laurent 2008 (`Collatz/LaurentCycles.lean`), usa `native_decide` (K ≥ 190 537)
- [x] m = 3: lema G3 probado (ronda 19), no hay 3-ciclos con Laurent (`Collatz/ThreeCycle.lean`); LP α₃ = 0,196
- [ ] m = 4 con el mismo método (α₄ = 0,110 > 0,085): 256 casos de `linarith` + variante de `key_real` con α = 1/10
- [x] Laurent verificado en la fuente (2026-12-11): Cor. 1 y 2, Tabla 1; `LaurentBound` es más débil que el Cor. 2
- [x] Hipótesis literal: `Collatz/LaurentCor.lean` (`Cor2`, `Cor2Table`, `laurentBound_of_cor2`); 1-, 2-, 3-ciclos bajo `Cor2 10 25.2`
- [ ] m = 5, 6: con el Cor. 2 literal (par m = 12, C₂ = 23,4) el umbral baja a 0,0359 < α₆ = 0,0394; 3125 y 46 656
      ramas, con certificados generados. m = 7 pide K ≳ 300 000
- [ ] Cotas de ciclos más altas: el próximo salto pide ~57× el cómputo de 2^34; sin técnica nueva, no
- [x] G(t) ≤ ⌈3t/2⌉ para todo t en C_2, C_3 (subaditividad)
- [x] Kurtz–Simon Π₂-completo (`Conway.allReachOne_pi2Complete`, `Collatz/KurtzSimonPi2.lean`)
- [x] `Collatz/Frontier.lean`: atlas de la frontera

### Contexto — Ronda 20: motor de exploración (2026-12-11)
- [x] Motor `scripts/explore/` (genoma, juez automático, Pareto, MAP-Elites, encargos) + historia de las rondas 1–19
- [x] Generación 1: 30 ideas, 2 jueces adversarios; mapa en `Ideas/explorador_mapa.md`
- [x] t1 + t3: `Collatz/Liouville2.lean` (`liouville`, `no_long_square`, `periodic_of_squares`); sin órbitas sturmianas (con ADQZ 2001)
- [ ] Candidatas restantes: i6 (barrera de Skolem), i7 (Kurtz–Simon relativamente primo)
- [x] Generación 2 (cupo de enfoques): 55/56 celdas; cuña KL–subidas trabada en el conteo más allá de log x pasos
- [ ] Candidatas gen 2: c1 en Lean (exponente ≤ log₂3, extiende `Liouville2`), dicotomía de divergentes (KL como hipótesis), i2 (Rhin, τ = σ)
- [ ] Agregar Wirsching (densidad de predecesores) a `docs/prior_art_global.md`
- [ ] (en pausa) m = 4, 5, 6 con `Cor2 12 23.4`

## Laboratorio de ideas (desde 2026-11-23)
Cinco rondas documentadas en `Ideas/LAB.md`: minería de literatura, catálogo de Chang (29 paradigmas),
etiquetado semántico + matrices (`scripts/labelled_*.py`), obstrucción de logaritmo discreto (colapsa en
Hercher `m ≥ 92`), problema de Erdős. Síntesis: toda vía termina en probar algo sobre UNA órbita concreta.
Hecho (ronda 18): `Collatz/Frontier.lean` (atlas de enunciados abiertos + reducciones verificadas).

## Estado de los `sorry`
| Teorema | Archivo | Estado |
|---|---|---|
| `collatz_iff` | `Collatz/Reductions.lean` | ✅ demostrado |
| `no_nontrivial_cycles` | `Collatz/Main.lean` | abierto |
| `no_divergent_orbits` | `Collatz/Main.lean` | abierto |
