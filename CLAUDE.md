# Collatz en Lean 4

Proyecto Lake (Lean `v4.33.1` + Mathlib) para formalizar la conjetura de Collatz y resultados parciales.

## Estructura
- `Collatz/Basic.lean`: definiciones (`T`, `iter`, `Collatz`) y resultados demostrados:
  potencias de 2, descenso de pares y de n ≡ 1 (mod 4), reducción `collatz_of_descent`
  y verificación con `native_decide` hasta 1000.
- `Collatz/Reductions.lean`: `collatz_iff` (Collatz ⟺ sin ciclos no triviales ∧ sin divergencia).
- `Collatz/Forge/`: librería importada de CollatzForge (namespace `Collatz`, ~3500 líneas, 0 sorry).
  Usa sus propias definiciones (`Collatz.collatz`, `Collatz.T` **acelerado**, `Collatz.syracuse`).
  Tarda ~6 min en compilar desde cero (verificación en el kernel de `n < 600001`).
  Docs originales en `docs/forge/` (journal, known, strategy, prior_art).
- `Collatz/Bridge.lean`: equivalencias entre las dos convenciones y `cycle_period_ge` (período ≥ 2301).
  Ojo: el `T` de la raíz es el mapa clásico; `Collatz.T` es el acelerado.
- `Collatz/CycleBound.lean` + `Collatz/CycleBound/` (**generados** por `scripts/gen_cycle_blocks.py`):
  `cycle_period_ge_15601` (incondicional, kernel): criba de Terras mod 2^20 + descenso de los impares < 81 788 928.
  **Memoria:** cada bloque `decide +kernel` usa ~0,65 GB propios; los 16 archivos `Res*` están en dos
  cadenas de imports para que `lake` compile a lo sumo dos a la vez (~30 min reales desde cero). No agrandar
  los bloques ni romper las cadenas: un intento con bloques 8× más grandes en paralelo colgó una máquina de 16 GB.
- `Collatz/Eliahou.lean` + `Collatz/EliahouBounds.lean`: Eliahou paramétrico por vecinos de Farey (`farey_mediant`,
  `syracuse_cycle_ge_of_farey`; certificados de `scripts/eliahou_cert.py`, cotas de `log 2`/`log 3` por la serie de
  `log(1-x)` a 10⁻²⁶). Instancias: 15 601 sin la tabla (`syracuse_cycle_length_ge_15601_farey`) y, **condicional** a
  la hipótesis explícita "todo n < 2^71 llega a 1" (Barina), `cycle_period_ge_of_verified_2_71`: período ≥ 72 057 431 991.
- `Collatz/CycleBound32.lean` + `CycleBound32Period.lean`: `cycle_period_ge_79335` (descenso de los impares < 2^32 con
  **`native_decide`**: axioma extra `residues_2_32._native...`; ~30 min y ~5,7 GB al compilar, no correrlo en paralelo con
  otros builds pesados). La cota de kernel sigue siendo 15 601.
- `Collatz/CycleBound34.lean` + `CycleBound34/Part0–3` + `CycleBound34Period.lean`: `cycle_period_ge_190537` (descenso < 2^34
  con `native_decide`, cuatro partes encadenadas, **~3,9 h** y ~5,7 GB desde cero).
- `Collatz/Steiner.lean` (namespace `Steiner`): no hay 1-ciclos no triviales (Steiner 1977), `no_one_cycle`, **condicional** a
  la cota de Rhin (1987) como hipótesis explícita `RhinBound H₀` (H₀ ≤ 241; umbral exacto de Rhin no verificado en la
  fuente original). Incondicional para k ≤ 240 (`no_one_cycle_of_small`, `decide +kernel` ~1 GB). Nota: `Ideas/steiner.md`.
- `Collatz/Terras.lean` (namespace `TerrasDensity`): teorema de Terras, `tendsto_nonDesc` (los `n < N` que nunca bajan de sí
  mismos son o(N)); prueba por conteo con pesos y Chernoff con 3⁵ < 2⁸. `Collatz/TerrasBridge.lean`: `collatz_of_all_desc`.
- `Collatz/TwoCycle.lean` (namespace `Collatz.TwoCycle`): no hay 2-ciclos (`no_two_cycle`), **condicional** a `Steiner.RhinBound`
  (H₀ ≤ 1000). Prueba elemental nuestra: `key_ineq` (D(2^K − 3^{k₁}) ≤ 3^{2k₁+k₂}) + `K ≥ 15601` + Rhin; sin cómputo finito.
- `Collatz/RunCycle.lean` (namespace `Collatz.RunCycle`): ciclos como listas de tramos (`RunsFrom`), `cycle_eq`, `prod_eq`
  (identidad por tramos) y `criterion` (condición necesaria para todo ciclo, condicional a Rhin).
- `scripts/mcycle_runs_check.py`: identidad por tramos y cotas de `Ideas/ciclos_por_tramos.md` sobre ciclos de 3x+d.
- Ronda 18: `Collatz/LaurentCycles.lean` (namespace `Collatz.Laurent`): 1- y 2-ciclos condicionales a `LaurentBound`
  (Laurent 2008, dos logaritmos, sin umbral; usa `native_decide` vía `K ≥ 190 537`). `Collatz/Presburger.lean`
  (`Collatz.PresburgerBarrier.no_presburger_ranking`: ninguna función de rango definible en Presburger, vía Mathlib).
  `Collatz/KurtzSimonPi2.lean` (`Conway.allReachOne_pi2Complete`, Π₂ explícita). `Collatz/Frontier.lean` (atlas de la
  frontera: enunciados abiertos como `def` + reducciones). Scripts `scripts/s2_*.py` (sobreviviente 2),
  `scripts/mcycle_weak_integrality.py`. Notas: `Ideas/certificados_marcadores.md`, `Ideas/presburger.md`.
- `Collatz/LaurentCor.lean` (namespace `Collatz.LaurentCor`): el Corolario 2 de Laurent (2008) **al pie de la letra** para
  α₁ = 3, α₂ = 2 (`Cor2 m C`, `Cor2Table`; verificado en la fuente el 11/12) y `laurentBound_of_cor2` (implica la forma
  debilitada `LaurentBound`); 1-, 2- y 3-ciclos bajo `Cor2 10 25.2`. Usar `Cor2` como hipótesis en lo nuevo.
- Ronda 19: `Collatz/ThreeCycle.lean` (namespace `Collatz.ThreeCycle`): lema G3 y `no_three_cycle` (sin 3-ciclos,
  condicional a `LaurentBound`; identidad por tramos + integralidad + programa lineal `lp3`). Scripts `scripts/g3_lp.py`
  (exponentes αₘ), `scripts/g3_brute.py`.
- `Collatz/Paradoxical.lean` (ronda 17, namespace `Paradoxical`): sándwich por bloques (`two_pow_mul_le`,
  `exists_small_of_paradoxical`). Cómputo asociado: `scripts/paradoxical_all.c` (todos los paradójicos con n ≤ N) y
  `scripts/paradoxical_exact.py` (por tipo, ramificación y poda). Nota: `Ideas/paradojicos.md`.
- Ronda 16: `scripts/idea_filter/` (filtro de ideas: adversarios + criterios F1–F7; `python3 -m scripts.idea_filter`),
  `scripts/cycle_word_rigidity.py`, `scripts/antihydra.py` (usa gmpy2: `pip install --user gmpy2`), `scripts/paradoxical_enum.py`.
  Notas: `Ideas/filtro_ideas.md`, `Ideas/rigidez_ciclos.md`, `Ideas/antihydra.md`.
- `Collatz/Rewriting.lean`: sistema de reescritura de Yolcu–Aaronson–Heule (namespace `SRS`) y `collatz_iff_terminates`.
- `Collatz/Rewriting/`: `Natural.lean`/`Arctic.lean` (verificador de interpretaciones matriciales),
  `SubsystemsNat.lean`/`SubsystemsArc.lean` (**generados** por `scripts/certs.py --gen <dir-proofs>`; no editar a mano),
  `Subsystems.lean` (`termIn_without`: los 11 subsistemas terminan),
  `FarkasCert.lean` (**generado**), `Farkas.lean` (`farkas_convergent`) y
  `AllWords.lean` (Lema 3.16: `collatz_iff_terminatesAll`, terminación sobre todas las palabras),
  `Neighbors.lean` (vecinos `t◁ → e◁` de `𝒯`: en 3x−1 y 3x−3 no se elimina ninguna regla).
- `scripts/neighbors.py`, `neighbor_matrix.py`, `neighbor_classes.py`: vecinos de `𝒯` y filtro de clases de certificados con z3 (`pip install --user z3-solver`).
- `scripts/labelled_neighbors.py`, `labelled_search.py`: etiquetado semántico mod m de `𝒯` (laboratorio, ronda 3).
- `Collatz/Opfer.lean`: el algoritmo de aniquilación de Opfer (2011) es el mapa de Collatz; `theorem_4_17_iff_collatz`.
- `Collatz/Conway.lean` + `Collatz/Conway/`: indecidibilidad de Conway (1972), namespace `Conway`. Cadena:
  `While.lean` (programas WHILE con registros, renombre, spec `Prog.Computes`) → `Compile.lean`
  (`computes_of_partrec'`: toda `Nat.Partrec'` se compila) → `Minsky.lean` (`Prog.toMachine_halts`) →
  `Fractran.lean` (codificación en primos, `orbit`) → `Conway.lean` (`conway_undecidable_fixed`,
  `conway_undecidable`, `conway_undecidable_one`; reducción desde `ComputablePred.halting_problem`).
- `Collatz/KurtzSimon.lean`: Kurtz–Simon (2007), "¿toda órbita llega a 1?" para funciones afines no es r.e. ni
  co-r.e. (`allReachOne_not_re`, `allReachOne_not_core`, `ks_reduction`); Teorema 1 tal cual: `allReachOne_iff_total`
  (`c` total ⟺ toda órbita llega a 1). Usa `Conway/Mortal.lean` (programas con
  bucles `for` salen de su código desde cualquier configuración), `Conway/Outer.lean` (bucle externo
  `while F(m,x) ≠ 0`) y `Conway/Affine.lean` (función afín `kstep`: FRACTRAN + limpieza + `n ↦ (n+1)/2`).
- `Collatz/MixedPoint.lean` (ronda 12, namespace `Mixed`): barrera del punto mixto (−1 en ℤ₂, 0 en ℤ₃). `ball_ge`: si
  `n ≡ −1 (2^(R+1))` y `n ≡ 0 (3^(R+1))`, nada a distancia ≤ R en el grafo no dirigido de `T` es menor que `n`;
  `no_bounded_descent`: ningún radio fijo alcanza para el descenso. Prueba de la conjetura C1 (`Ideas/induccion_reforzada.md`).
- `Collatz/Forced.lean` + `Collatz/Forced/Certs.lean` (**generado** por `python3 scripts/drift_cert.py --lean`):
  clases de residuos forzadas (toda órbita que no llega a 1 pasa por `A` mod `2^m`), certificado entero de deriva y pines
  (versión entera del Teorema A de rStation collatz_32), `Cert.forced` y 24 instancias verificadas con `decide +kernel`.
- `Collatz/Density.lean`: ronda 9; `collatz_iff_density_one` / `collatz_iff_logDensity_one` (Collatz ⟺ densidad
  natural / logarítmica 1 de los que llegan a 1; `scripts/tree_density.py` mide densidades de árboles de predecesores),
  con la densidad positiva de predecesores (M2 de ProofAtlas) como hipótesis explícita `PredDensity`; puente
  `M2.predDensity_of_statement` desde el enunciado literal de M2 (fidelidad: `scripts/m2_fidelity/`, se corre en un clon de ConjectureA).
- `Collatz/Carries.lean`: con cualquier regla de acarreo, el paso `n + 2n + 1` es inyectivo sobre las últimas m cifras.
- `scripts/carry_*.py`: escalera de acarreos `C_k` (ronda 6): `carry_trunc` (mapa), `carry_potential*` (LP de potenciales
  locales), `carry_srs*` (SRS + certificados de largo acotado; `carry_srs_sat.py` usa python-sat/CaDiCaL). Ver `Ideas/acarreos.md`.
- `scripts/two_base_potential.py` (muestras) y `scripts/two_base_exact.py` (LP exacto sobre transductores): ronda 10,
  potenciales que leen en base 2 y 3 a la vez. Ver `Ideas/dos_bases.md`.
- Ronda 11 (`Ideas/potenciales_no_locales.md`, `dinamica_holomorfa.md`, `induccion_reforzada.md`, `familia_3xa.md`):
  scripts `scripts/nl_*.py`, `hol_*.py`, `ind_*.py`, `fam_*.py`.
- `Ideas/LAB.md`: laboratorio de ideas hacia la prueba completa (protocolo, rondas, síntesis).
- `Collatz/Liouville2.lean` (namespace `Collatz.Liouville2`, ronda 20): Liouville 2-ádico para palabras de paridad
  (`liouville`, `no_long_square`: período de un cuadrado inicial ≤ 2,41 log₂(n+1); `periodic_of_squares`). Corolario en
  papel con ADQZ 2001: ningún entero tiene palabra de paridad sturmiana. Nota: `Ideas/liouville2.md`.
- Ronda 20: `scripts/explore/` (motor de calidad-diversidad: `python3 -m scripts.explore juzgar|ingerir|veredicto|mapa|frente|encargo`;
  población en `scripts/explore/data/poblacion.json`, historia en `historia.py`). Notas: `Ideas/explorador.md`, mapa generado
  `Ideas/explorador_mapa.md` (no editar a mano).
- `docs/prior_art_rewriting.md`: prior art de la Fase 4 (Nashida 2026: barreras en Lean).
- `book/es/`: curso didáctico (mdBook, como el de IndivisibleStochasticMechanics): `mdbook build book/es` → `book/html/es/` (ignorado). Sólo ES; se publica en el sitio bajo `/libro/` (job de `pages.yml`).
- `docs/libro_collatz.md`: el recorrido completo del proyecto, en castellano, didáctico y autocontenido (mantenerlo al día).
- `scripts/run_cubes.sh`: búsqueda SAT partida en casos (cube and conquer) con guardián de memoria; salida en `.sat_runs/` (ignorada).
- `scripts/certs.py`: parser/chequeo de certificados de YAH; `scripts/srs.py`, `scripts/farkas_check.py`: chequeos numéricos.
- `Collatz/Main.lean`: los dos objetivos abiertos (`sorry`) y `collatz_conjecture`.
- `site/`: blog público (Jekyll, GitHub Pages, EN por defecto + ES en `site/es/`, emparejados por `ref:`).
  Borradores sin publicar en `site/_drafts/`; se publican de a uno (EN + ES). Cada afirmación lleva etiqueta
  (verified in Lean / literature / heuristic / open). Imagen para redes: `scripts/make_og_image.py`.
- `README.md`, `CONTRIBUTING.md`, `LICENSE` (Apache-2.0), `NOTICE`: cara pública del repo (en inglés).
  `.codex/` y `AGENTS.md` son del usuario: no commitearlos.
- `PLAN.md`: plan de trabajo por fases; mantenerlo actualizado. `Ideas/`: una idea por archivo (ver `_PLANTILLA.md`).
- `scripts/verify.py`: verificación numérica del descenso (`python3 scripts/verify.py 10000000`).

## Reglas
- La conjetura de Collatz es un **problema abierto**. Nunca declarar "demostrado" algo que use
  `sorry`, `admit`, `axiom` nuevos o hipótesis que equivalgan a la conjetura.
- Antes de afirmar que un teorema está probado: `lake build` sin errores y
  `#print axioms <teorema>` mostrando solo `propext`, `Classical.choice`, `Quot.sound`
  (más un axioma `..._native.native_decide.ax_...` si se usa `native_decide`).
  Nunca `sorryAx`. Chequeo rápido: `lake env lean scripts/Axioms.lean`.
- Lo abierto queda marcado con `sorry` y un comentario explicando qué falta.
- Preferir lemas de Mathlib; buscar con las herramientas del MCP `lean-lsp` (leansearch, loogle).

## Comandos
- `lake build` — compila todo.
- `lake env lean Collatz/Basic.lean` — chequea un archivo.
