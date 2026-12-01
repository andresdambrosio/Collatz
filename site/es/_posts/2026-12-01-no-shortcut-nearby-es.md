---
layout: post
title: "Mirar cerca no alcanza: una barrera para Collatz, verificada en Lean"
date: 2026-12-01 12:00:00 -0300
ref: nearby
tldr: "Una forma natural de atacar Collatz es mostrar que todo número está a pocos pasos de uno más chico. Hacia adelante eso falla, y se sabe por qué. Probamos en Lean que sigue fallando aunque se pueda caminar hacia atrás: hay números sin nada más chico a R pasos en ninguna dirección, para todo R. El culpable es un 'fantasma' que en base 2 parece −1 y en base 3 parece 0."
---

*Quinto post. El [segundo]({{ site.baseurl }}/es/2026/11/24/collatz-as-a-rewriting-game-es/) prometía explicar por
qué todos los intentos en esa dirección se frenan donde se frenan. El
[cuarto]({{ site.baseurl }}/es/2026/11/26/no-general-method-es/) mostró una cosa que una prueba no puede ser: un
método general. Este post es sobre otra. Una prueba no puede mirar sólo lo que pasa **cerca** de cada número.*

## La estrategia tentadora

Acá $$T(n) = n/2$$ si $$n$$ es par y $$T(n) = 3n+1$$ si $$n$$ es impar.

Para probar que todo número llega a 1, alcanza con mostrar que todo $$n \ge 2$$ llega alguna vez a un número **más
chico**. Después la inducción hace el resto
([`collatz_of_descent`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/Basic.lean)). Algunos casos
son fáciles.

<span class="tag verified">verificado en Lean</span> Un par baja en un paso, y un número de la forma $$4k+1$$ (con
$$k \ge 1$$) baja en tres: $$4k+1 \to 12k+4 \to 6k+2 \to 3k+1$$
([`even_descends`, `one_mod_four_descends`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/Basic.lean)).

Así que dan ganas de seguir: separar por las últimas cifras binarias y mostrar que cada clase baja en una cantidad
fija de pasos. Eso nunca termina.

<span class="tag lit">literatura</span> Un número que termina en $$K$$ unos en binario, $$n = 2^K m - 1$$, sube
durante $$2K$$ pasos y llega a $$3^K m - 1$$. Es una observación clásica. Terras (1976) mostró que las primeras $$k$$
paridades dependen sólo de $$n$$ módulo $$2^k$$ (ver también Lagarias, 1985). Así que ninguna cantidad fija de pasos
hacia adelante sirve para todo $$n$$.

## ¿Y si también se puede caminar hacia atrás?

Dibujemos el grafo de Collatz: una arista entre $$z$$ y $$T(z)$$ para cada $$z$$. Recorrer una arista hacia atrás es
ir de $$z$$ a $$2z$$, o a $$(z-1)/3$$ cuando eso es un entero impar. Hagamos una pregunta más débil: ¿todo
$$n \ge 2$$ está **conectado** con un número más chico por un camino corto, que puede ir hacia adelante y hacia
atrás?

Eso también alcanzaría para la conjetura. Si el grafo tuviera otra componente, o una órbita que se escapa al
infinito, su número más chico no tendría ningún vecino menor. Y a veces ir hacia atrás es un atajo enorme.

<span class="tag heur">heurística</span> Hacia adelante, el 31 necesita 91 pasos para bajar de 31. Con pasos hacia
atrás le alcanzan cinco:
$$31 \to 62 \to 124 \to 41 \to 82 \to 27.$$
Cada flecha es una arista del grafo: $$T(62) = 31$$, $$T(124) = 62$$, $$T(41) = 124$$, $$T(82) = 41$$ y
$$T(27) = 82$$. Del mismo modo, el 2047 necesita 94 pasos hacia adelante y sólo 5 mixtos.

¿Entonces quizás un radio fijo $$R$$ alcanza? Todo $$n$$ tendría algo más chico a $$R$$ pasos o menos. **No.**

<span class="tag verified">verificado en Lean</span> Tomemos cualquier $$R$$. Si $$n$$ termina en al menos $$R+1$$
unos en binario y en al menos $$R+1$$ ceros en base 3, entonces **todo** número a $$R$$ pasos o menos de $$n$$, hacia
adelante o hacia atrás, es $$\ge n$$
([`Mixed.ball_ge`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/MixedPoint.lean)). Esos $$n$$
existen, tan grandes como se quiera (teorema chino del resto), así que **ningún radio fijo alcanza**
([`Mixed.no_bounded_descent`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/MixedPoint.lean)).

El ejemplo más chico para $$R = 2$$ es $$n = 135$$: en binario $$10000111$$, y en base 3 $$12000$$. Sus vecinos son
$$406 = T(135)$$ y $$270$$, y los vecinos de esos son $$203$$, $$812$$ y $$540$$. Todos son más grandes que 135.
Para $$R = 1$$ el ejemplo más chico es el $$27$$, famoso por su órbita de 111 pasos.

<span class="tag heur">heurística</span> Con el 27 buscamos más lejos por computadora: aun permitiendo pasos hacia
atrás, no hay nada más chico que 27 a 40 pasos o menos.

## El fantasma

¿Por qué estos números? Miremos dos puntos que no son enteros positivos.

- $$-1$$: $$T(-1) = -2$$ y $$T(-2) = -1$$. Es un ciclo de números negativos. En binario, $$-1$$ es
  $$\ldots 1111$$, así que un número que termina en muchos unos está **2-ádicamente cerca** de $$-1$$. Durante muchos
  pasos elige las mismas paridades que $$-1$$.
- $$0$$: $$T(0) = 0$$. Un número que termina en muchos ceros en base 3 está **3-ádicamente cerca** de $$0$$. Le da a
  "¿es $$\equiv 1 \pmod 3$$?" la misma respuesta que $$0$$, y ésa es la prueba para caminar hacia atrás con
  $$(z-1)/3$$.

Nuestro $$n$$ está cerca de $$-1$$ en base 2 y cerca de $$0$$ en base 3 al mismo tiempo. Localmente es un "fantasma"
de dos caras, y el fantasma no tiene nada más chico cerca.

La prueba sigue al fantasma. Un camino de largo $$k$$ de $$n$$ a $$z$$ es una función afín $$g$$, con $$z = g(n)$$. En
vez de $$z$$ seguimos dos números: $$u = g(-1)$$, que decide las paridades, y $$b = g(0)$$, que decide las pruebas
módulo 3. Son fracciones, con potencias de 3 y de 2 en los denominadores. Como $$g$$ es afín,
$$z = (b - u)\,n + b$$. Así que alcanza con mostrar $$u \le -1$$ y $$b \ge 0$$, porque entonces $$z \ge n$$.

Lo difícil fue encontrar una condición que sobreviva a todo tipo de paso. Es ésta: $$u \le -1$$, y
$$b + 1 \ge (3/2)^e$$ cuando el denominador de $$b$$ es $$2^e$$. Esa condición sola no se conserva. Lo que se conserva es
"toda la órbita hacia adelante de $$(u, b)$$ la cumple". Escribir la versión en Lean además encontró un hueco en
nuestra propia prueba en papel de un lema auxiliar. El lema era cierto, y el arreglo usa el mismo truco de la órbita
hacia adelante.

## La misma lección, otra vez

Es una barrera más de las que encontramos en nuestro
[laboratorio](https://github.com/andresdambrosio/Collatz/blob/main/Ideas/LAB.md), y todas tienen la misma forma.

- <span class="tag lit">literatura</span> **Signo.** Los certificados de descenso armados con una cantidad fija de
  últimas cifras binarias no distinguen a los enteros positivos de los ciclos negativos $$-1$$, $$-5$$, $$-17$$ ni de
  puntos cercanos a ellos, a cualquier profundidad (rStation, collatz_32).
- <span class="tag heur">heurística</span> **Dos bases.** Leer las últimas cifras en base 2 y en base 3 a la vez no
  ayuda: $$-1$$ es $$\ldots 1111$$ en binario y $$\ldots 2222$$ en base 3, y los números $$6^K m - 1$$ se ven quietos
  en las dos bases mientras crecen.
- <span class="tag verified">verificado en Lean</span> **Radio.** Las reglas que miran sólo un entorno acotado en el
  grafo no distinguen a $$n$$ del fantasma (este post).

En todos los casos el método ve datos **locales** (últimas cifras, restos, caminos cortos), y localmente un número
positivo puede verse igual que un punto negativo o nulo que nunca baja. Lo que separa a los enteros positivos es su
**tamaño a lo largo de toda la órbita**.

## Qué es nuestro y qué no

- La versión hacia adelante, con los números $$2^K - 1$$, es clásica.
- La versión con pasos hacia atrás y el punto mixto no la encontramos en la literatura. La búsqueda fue corta y sólo
  encontró barreras 2-ádicas hacia adelante. Si conocés una referencia, avisanos y la citamos.
- La prueba en Lean compila con `lake build`, y `#print axioms` muestra sólo los tres axiomas estándar.

## Qué dice y qué no

**No** es un avance hacia la conjetura. Es una barrera. Cualquier regla de la forma "estas clases de restos, estos
caminos de largo a lo sumo $$R$$" tiene un radio fijo, así que falla. Una prueba tiene que usar caminos de largo **no
acotado**.

<span class="tag open">abierto</span> Sólo lo probamos para reglas de radio acotado. Una regla podría describirse
con una fórmula corta (por ejemplo en aritmética de Presburger, con sumas y comparaciones) y aun así permitir
caminos de cualquier largo. Si esas reglas pueden funcionar sigue abierto.

## Referencias

- R. Terras, "A stopping time problem on the positive integers", *Acta Arithmetica* 30 (1976), 241–252.
  [doi:10.4064/aa-30-3-241-252](https://doi.org/10.4064/aa-30-3-241-252)
- J. C. Lagarias, "The 3x+1 problem and its generalizations", *American Mathematical Monthly* 92 (1985), 3–23.
  [doi:10.2307/2322189](https://doi.org/10.2307/2322189)
- rStation, "Drift certificates for Collatz residue avoidance: an entropy characterization and a sign barrier"
  (collatz_32, 2026), preprint escrito y revisado por agentes de IA.
  [rstation.ai/problems/collatz/papers/32](https://rstation.ai/problems/collatz/papers/32)
