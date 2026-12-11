# Idea: un motor de exploración por calidad-diversidad (ronda 20)

**Estado:** motor hecho; generación 1 cerrada; candidata t1 + t3 probada (`Ideas/liouville2.md`); generación 2 cerrada
**Frente:** ambos (con la divergencia como objetivo explícito)
**Código:** `scripts/explore/` (`python3 -m scripts.explore`), datos en `scripts/explore/data/poblacion.json`

## Por qué

Diecinueve rondas dejaron un patrón: del 1 al 11 exploramos a lo ancho; del 12 en adelante, casi todo fue sobre
ciclos, porque ahí hay herramientas y los resultados salen. Pero aunque se excluyeran todos los ciclos, Collatz no se
sigue (`collatz_iff`): falta la divergencia. El árbol nos tragó. Este motor es la vista de bosque: un mapa del espacio
de enfoques, con cada celda marcada como explorada (con su testigo), viva o vacía, y una forma sistemática de llenar
las vacías.

**Por qué calidad-diversidad y no un genético puro.** Un genético clásico converge a un óptimo y concentra la
población ahí: es lo que hicimos a mano con los ciclos. MAP-Elites guarda una élite por celda de una grilla de
descriptores, así que premia la cobertura. El frente de Pareto decide qué se prueba primero.

## El genoma (`genoma.py`)

| eje | valores |
|---|---|
| objeto (grilla) | órbita, árbol inverso, ciclo, medida, extensión (ℤ₂, ℤ₃, ℂ, …), autómata/reescritura, lógica |
| argumento (grilla) | potencial, invariante, contraejemplo mínimo, ergódico, diofántico, conteo, certificado, transferencia |
| puente | no necesita, casi todos → todos, local → global, finito → infinito, reducción |
| frente | ciclos, divergencia |
| ingredientes | tres, signo, tamaño, integralidad, largo no acotado, multiplicación (fuera de Presburger) |
| banderas | por clases de restos, radio acotado, uniforme sobre funciones afines |

Más: afirmación, experimento falsable en ≤ 1 día, retorno parcial (qué queda si falla), puntajes y veredictos.

## Los jueces (`jueces.py`)

El juez automático traduce las barreras del proyecto en reglas sobre el genoma; cada regla cita su fuente:
F1 (5x+1), F2 (ciclos negativos y sombras), F3 (casi todos ≠ todos), F4 (`Mixed.no_bounded_descent`), F5 (Kohl, ronda
10), F6 (Böhm–Sontacchi: sin integralidad no se excluye ninguna palabra), F7 (3x+d), PB (`no_presburger_ranking`),
KS (Π₂-completitud de Kurtz–Simon), RF (reformulación), MITAD (sólo ciclos). Si la idea trae un predicado
ejecutable, corre además `scripts/idea_filter`. **Es necesario, no suficiente:** declara ingredientes, no los verifica.
Por eso hay jueces adversarios (subagentes) que controlan si el argumento usa de verdad lo que declara, si ya está en la
literatura y si probaría también algo falso (3x−1, 5x+1, 3x+d).

## Selección (`seleccion.py`)

Objetivos de Pareto (todos a maximizar): sin violaciones, novedad, falsabilidad, retorno parcial, toca divergencia,
costo bajo. La élite de cada celda es la de menor rango de Pareto. Las ideas históricas (rondas 1–19, `historia.py`)
entran como `cerradas`: marcan la celda como explorada sin ocuparla.

## Operadores (`operadores.py`)

Arman el encargo para un generador: **semilla** (celdas sin explorar), **mutación** (cambiar uno o dos ejes de una
élite), **cruce** (ingredientes de dos élites), **transferencia** (la técnica de un problema análogo resuelto),
**inversión** (una barrera como especificación: "hace falta X" ⇒ ideas con X por diseño). Al menos la mitad de cada
encargo tiene que tocar la divergencia.

## Protocolo de una generación

1. `encargo` × 3 operadores (semillas distintas) → tres generadores en paralelo, con perfiles distintos.
2. `ingerir` → juez automático.
3. Jueces adversarios sobre las vivas → `veredicto`.
4. `mapa` → frente de Pareto; se eligen ≤ 3 candidatas y se corre su experimento de un día.
5. Lo que el experimento deja (dato, barrera, teorema) vuelve como retorno parcial; la idea queda viva, muerta o
   cerrada. Presupuesto fijo por generación: no hay rondas automáticas sin fin.

## Advertencias

- Nada de esto genera la idea profunda que falta. Las poblaciones generadas por modelos tienden a la literatura conocida;
  los puntajes de novedad son autodeclarados hasta que pasa el juez de literatura.
- El valor es la cobertura, salir del sesgo del árbol y que cada idea muera rápido con un testigo.

## Diagnóstico de la generación 0 (historia)

22 ideas de las rondas 1–19 ocupan 16 de 56 celdas. Sin tocar: **todo el árbol inverso** (Krasikov–Lagarias es lo
único con cotas para todo n y nunca lo trabajamos), casi todo lo ergódico (sólo la familia 3x+a) y los diofánticos
fuera de ciclos.

## Generación 1 (2026-12-11)

Tres generadores en paralelo (semilla en celdas vacías, transferencia, inversión de barreras; 10 ideas cada uno) y dos
jueces adversarios (literatura; solidez con cómputo). Resultado en `Ideas/explorador_mapa.md`.

- **Cobertura:** 36/56 celdas exploradas (antes 16), 21 con élite viva. Sin tocar todavía: 20 celdas, entre ellas
  árbol inverso × {potencial, invariante, conteo, ergódico} y medida × {potencial, invariante, contraejemplo mínimo}.
- **Tipos:** de las 30 ideas, sólo 9 eran enfoques de prueba; el resto, barreras, datos, lemas o juguetes. De los
  enfoques, 2 murieron por barreras (s5: F1/F6/PB; s10: F2) y 2 quedaron cerrados por el juez de solidez: los
  programas lineales de i2 (rango en log n, s₂, s₃, v₂, v₃) e i9 (factorizaciones de n y n+1) son infactibles, con
  testigos de Farkas.
- **Muertas por contraejemplo:** t4 (S(w) mod p sobreyectiva: falso, p = 31282850202880064644204601069 divide
  2^97 − 3^61, es mayor que C(97,61) y 2 es raíz primitiva; verificado a mano) y s2 (ley armónica de cuencas: en 3x+13,
  cinco ciclos con el mismo Σ1/x tienen densidades de 0,020 a 0,047).
- **Literatura:** s7 (𝔽₂[x]) está en Nichols 2016; t8 (S-unidades) en Evertse 1984 y Verger-Gaugry; s6 en Cox 2012;
  s8 en Lagarias–Weiss 1992. Sin antecedente en búsqueda rápida: i6, i7, t1/t3 (aplicado a Collatz), i1.
- **Candidatas** (juicio a mano sobre el frente):
  1. **i6, barrera de Skolem**: ningún rango definible en (ℕ, ·) con congruencias baja en cada paso (automorfismos
     que permutan primos + cadenas L_{i+1} = (3L_i + 1)/2 + Maynard 2016, Thm 3.1). Núcleo verificado por el juez; es
     la dual de `no_presburger_ranking`: juntas dicen que un rango tiene que mezclar suma y producto.
  2. **t1 + t3, Liouville 2-ádico**: si la palabra de paridad de n empieza con V seguida de q símbolos más de V
     (n no periódico con palabra V), entonces 2^q < (n+1)(3/2)^k; corolario: ninguna órbita entera es sturmiana.
     Elemental, formalizable en Lean, y del lado de la **divergencia**. Sin violaciones para n < 2^21, p ≤ 24.
  3. **i7, Kurtz–Simon dentro de los mapas relativamente primos** (los que preservan Haar, como 3x+1): si sigue siendo
     Π₂-completo, la indecidibilidad no depende de las ramas degeneradas de FRACTRAN.
- **Lección para la generación 2:** los generadores producen con más facilidad barreras que enfoques. Hace falta un
  cupo de enfoques y un operador que tome las barreras nuevas (i6 + PB) como especificación conjunta.

## Generación 2 (2026-12-11)

Cambios al motor: tipo `lema`; cupo de enfoques (≥ 7 de 10) y contexto de resultados nuevos en los encargos. Tres
generadores (semilla, cruce, inversión conjunta de barreras) y los dos jueces.

- **Cobertura:** 55/56 celdas exploradas, 32 con élite viva. 30 ideas, 21 enfoques (eran 9).
- **Muertas por el juez de solidez (11):** la hipótesis de ventana de s2 es falsa sin condiciones: el árbol de n está
  contenido en el de T(n), y en la órbita de 2^k − 1 (que pasa por 3^j·2^(k−j) − 1) el árbol crece como (3/2)^j; eso
  mata también s1, s3, s4, s7. s6: el término "+1 por palabra" domina para C > 1. s9: circular. c4 (i), c5, c10, i9:
  contraejemplos numéricos o hipótesis que no se cumplen (`scripts/explore/checks/g2/`).
- **La idea más instructiva: la cuña KL–subidas (s5).** Si n diverge, todo su árbol diverge, y Krasikov–Lagarias da
  ≥ x^0,84 predecesores ≤ x; así que si #{m ≤ x : la órbita de m llega a x^B} ≤ x^0,83 para infinitos x, no hay
  divergencia. Lógica correcta (juez), probablemente folklore. Medido: el exponente de ese conteo sigue 2 − B
  (0,69 para B = 1,3, verificado aparte hasta x = 2^24); 3x−1 da lo mismo y 5x+1 no tiene cuña (exponente 1). **Dónde
  se traba:** el conteo por residuos 2-ádicos ve sólo ~log₂ x pasos, y las subidas que tardan más (hasta ~16·log₂ x)
  son justamente las que hay que contar. Es la pared local → global otra vez, ahora con forma exacta. Afinamiento del
  juez de literatura: basta con "a lo sumo x^0,83 enteros divergentes ≤ x" (dicotomía: los divergentes son ninguno o al
  menos x^0,84).
- **Sólidas y baratas:** c1 (el exponente diofántico de Adamczewski–Bugeaud de la palabra de paridad de una órbita no
  periódica es ≤ log₂3; extiende `Liouville2` a preperíodo y potencias fraccionarias; ajustado al 94 %), i2 (con Rhin,
  τ(n) = σ(n) para n grande respecto de τ; folklore de Terras–Garner), c9 (barrera: Liouville es invisible para las
  medidas límite, así que no se cruza directo con argumentos ergódicos).
- **Literatura:** el programa de Wirsching (densidad uniforme de predecesores; DCDS 9 (2003); LNM 1681) se superpone
  con s2–s4 y no estaba en `docs/prior_art_global.md`.
- **Síntesis de las dos generaciones:** todas las rutas a la divergencia que sobrevivieron terminan en contar órbitas
  más allá de ~log x pasos, donde el conteo por residuos deja de ver enteros. Las barreras nuevas (Skolem, invisibilidad
  de Liouville, Fourier en ℤ/2^L) dicen lo mismo desde otros lados.
