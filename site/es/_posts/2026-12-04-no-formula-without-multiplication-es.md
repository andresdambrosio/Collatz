---
layout: post
title: "Sin producto no hay fórmula: la barrera de Presburger, verificada en Lean"
date: 2026-12-04 12:00:00 -0300
ref: presburger
tldr: "El post anterior dejó una pregunta abierta: ¿podría probar Collatz una función de rango escrita con sumas y comparaciones, pero sin producto? Probamos en Lean que no. Una función así es una unión finita de rayos, y el fantasma de −1 sube por uno de esos rayos dos pasos después de arrancar."
---

*Sexto post. El [quinto]({{ site.baseurl }}/es/2026/12/01/no-shortcut-nearby-es/) mostró que ninguna regla de radio
fijo puede probar Collatz, y terminaba con una pregunta abierta: ¿y las reglas que se describen con una fórmula corta,
con sumas pero sin producto? Este post la responde. Tampoco pueden.*

## Funciones de rango

Acá $$T(n) = n/2$$ si $$n$$ es par y $$T(n) = 3n+1$$ si $$n$$ es impar.

La manera estándar de probar que un proceso siempre se detiene es una **función de rango**: una función
$$f : \mathbb{N} \to \mathbb{N}$$ que baja en cada paso,
$$f(T(n)) < f(n) \quad \text{para todo } n \ge N.$$
Un número natural no puede bajar para siempre, así que toda órbita tendría que salir de la zona $$n \ge N$$, y de ahí
en adelante alcanza con un chequeo finito.

Para Collatz, una función así existe si y sólo si la conjetura es cierta. Si toda órbita llega a 1, la cantidad de
pasos que tarda es una función de rango. Así que la pregunta no es si existe, sino **con qué tipo de fórmula** se
podría escribir.

## La aritmética de Presburger

La aritmética de Presburger es la aritmética de los naturales con $$0$$, $$1$$, $$+$$ e $$=$$, pero **sin
producto**. Igual puede decir bastante. "$$n$$ es par" es $$\exists k\; n = k + k$$, "$$n < m$$" es
$$\exists k\; n + k + 1 = m$$, y los restos módulo cualquier número fijo se pueden expresar. Una función como "si
$$n \equiv 3 \pmod 8$$ entonces $$f(n) = 5n + 7$$, si no $$f(n) = 2n$$" es definible, y lo mismo cualquier otra que
sea afín en cada clase de restos.

Presburger probó en 1929 que esta teoría es decidible. El propio $$T$$ es definible en ella ($$3n+1$$ es
$$n+n+n+1$$). Entonces, para cada fórmula, "esto define una función de rango para $$T$$" es un enunciado de
Presburger, y una máquina lo puede chequear. Si existiera una fórmula así, una búsqueda por computadora la encontraría
y la certificaría. Por eso vale la pena descartar esta clase en forma explícita.

## El teorema

<span class="tag verified">verificado en Lean</span> Ninguna función cuyo gráfico sea definible en la aritmética de
Presburger, aun con parámetros, cumple $$f(T(n)) < f(n)$$ para todo $$n \ge N$$, para ningún $$N$$
([`PresburgerBarrier.no_presburger_ranking`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/Presburger.lean)).

La prueba tiene tres pasos.

**1. Conjuntos semilineales.** <span class="tag lit">literatura</span> Ginsburg y Spanier (1966) probaron que los
conjuntos definibles en Presburger son exactamente los **semilineales**: uniones finitas de conjuntos de la forma
$$a + \mathbb{N} v_1 + \dots + \mathbb{N} v_r$$. Este teorema ya está en Mathlib
([`presburger.definable_iff_isSemilinearSet`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/ModelTheory/Arithmetic/Presburger/Definability.lean),
de Dexin Zhang), y lo usamos tal cual.

**2. Rayos.** El gráfico de una función tiene un solo punto sobre cada $$x$$. Una pieza con dos generadores
independientes $$v$$ y $$w$$ tendría dos puntos distintos con la misma primera coordenada: $$a + w_0\, v$$ y
$$a + v_0\, w$$. Así que cada pieza es un punto o un **rayo** $$\{a + k v : k \in \mathbb{N}\}$$. A lo largo de un
rayo, la entrada crece con $$k$$ y el valor de $$f$$ nunca baja.

**3. El fantasma de −1.** $$-1$$ es un ciclo de números negativos: $$-1 \to -2 \to -1$$. Los números que están justo
debajo de un múltiplo de una potencia grande de 2 se comportan como él por un rato. Sea $$P$$ un múltiplo común de los
pasos de todos los rayos, $$M$$ grande y $$x_0 = 2PM - 1$$. Entonces $$x_0$$ es impar y
$$T(x_0) = 6PM - 2, \qquad T(T(x_0)) = 3PM - 1 = x_0 + PM.$$
Dos pasos después estamos en $$x_0$$ más un múltiplo del paso del rayo que contiene a $$x_0$$. Ese punto está en el
**mismo rayo**, más afuera, así que $$f(T(T(x_0))) \ge f(x_0)$$. Una función de rango necesita
$$f(T(T(x_0))) < f(T(x_0)) < f(x_0)$$. Contradicción.

La prueba en Lean compila con `lake build` y `#print axioms` muestra sólo los tres axiomas estándar. Para descartar
que la hipótesis fuera vacía por accidente, chequeamos también que el gráfico de la identidad es definible.

## Qué dice y qué no

El teorema descarta toda función de rango "afín por clases de restos", con cualquier módulo, y cualquier otra cosa que
la aritmética de Presburger pueda describir. Es la forma fuerte de la barrera del post anterior: una regla de radio
acotado es un caso particular.

**No** descarta funciones de rango que usen el producto. Algo como la cantidad de cifras binarias combinada con
información sobre esas cifras queda fuera de Presburger.

**No** es un avance hacia la prueba. Es una barrera: dice qué fórmulas no pueden ser el certificado.

## Qué es nuestro y qué no

- Ginsburg–Spanier y su formalización en Mathlib no son nuestros.
- El argumento de semilineales a rayos y al fantasma de −1 es corto. Probablemente sea folclore, pero no lo
  encontramos escrito ni formalizado. Si conocés una referencia, avisanos y la citamos.
- El testigo $$2PM - 1$$ es la barrera 2-ádica clásica hacia adelante: otra vez el fantasma de $$-1$$.

## También en esta ronda

- <span class="tag verified">verificado en Lean</span> Kurtz y Simon (2007) probaron que "toda órbita llega a 1",
  para funciones afines de este tipo, es $$\Pi_2$$-completo. El [cuarto post]({{ site.baseurl }}/es/2026/11/26/no-general-method-es/)
  tenía la parte "ni r.e. ni co-r.e.". Ahora el enunciado completo está en Lean
  ([`Conway.allReachOne_pi2Complete`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/KurtzSimonPi2.lean)),
  con la clase $$\Pi_2$$ definida por nosotros, porque Mathlib no tiene la jerarquía aritmética.
- <span class="tag verified">verificado en Lean, condicional</span> No hay ciclos con una o dos rachas de subida,
  suponiendo como hipótesis explícita una cota publicada de Laurent (2008) para $$|u_1 \log 2 - u_2 \log 3|$$
  ([`Collatz/LaurentCycles.lean`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/LaurentCycles.lean)).
  Es mucho más débil que la que usábamos antes (Rhin, 1987), pero no tiene un umbral que haya que verificar. Primero la
  citamos de segunda mano, de dos papers que la transcriben con constantes un poco distintas, y usamos la peor de las dos.
  *Actualización (11/12):* la verificamos en el paper de Laurent (Corolarios 1 y 2, Tabla 1). Las dos transcripciones
  son correctas, y nuestra hipótesis es más débil que lo que Laurent prueba.
- <span class="tag open">abierto</span> Los ciclos con tres o más rachas de subida. Un sondeo numérico sugiere que la
  desigualdad que mató el caso de dos rachas se extiende. En eso seguimos.

## Referencias

- M. Presburger, "Über die Vollständigkeit eines gewissen Systems der Arithmetik ganzer Zahlen, in welchem die
  Addition als einzige Operation hervortritt", *Comptes Rendus du I congrès de Mathématiciens des Pays Slaves*,
  Varsovia (1929), 92–101.
- S. Ginsburg, E. H. Spanier, "Semigroups, Presburger formulas, and languages", *Pacific Journal of Mathematics* 16
  (1966), 285–296. [doi:10.2140/pjm.1966.16.285](https://doi.org/10.2140/pjm.1966.16.285)
- D. Zhang, `Mathlib.ModelTheory.Arithmetic.Presburger.Definability` (Mathlib, 2025).
  [código](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/ModelTheory/Arithmetic/Presburger/Definability.lean)
- S. A. Kurtz, J. Simon, "The undecidability of the generalized Collatz problem", *TAMC 2007*, LNCS 4484, 542–553.
  [doi:10.1007/978-3-540-72504-6_49](https://doi.org/10.1007/978-3-540-72504-6_49)
- M. Laurent, "Linear forms in two logarithms and interpolation determinants II", *Acta Arithmetica* 133 (2008),
  325–348. [doi:10.4064/aa133-4-3](https://doi.org/10.4064/aa133-4-3)
