# Prior art: enfoques globales y puntuales (búsqueda del 2026-12-02)

Después de la ronda 13, cuatro búsquedas en paralelo con la misma pregunta: ¿hay alguna herramienta que haya probado algo
**puntual** sobre **una** órbita, o que combine tamaño real con restos de forma global? Cada agente verificó que sus links
resuelvan; las afirmaciones marcadas "(lectura del agente)" no se contrastaron con la prueba original.

## Conclusión

Ninguna fuente aporta la herramienta puntual que falta. Las cuatro búsquedas confirman la síntesis del laboratorio desde
afuera, y agregan tres cosas nuevas: una barrera limpia para ciclos, una explicación de por qué los casos resueltos se
resolvieron, y unos pocos candidatos concretos.

## 1. Barrera "sólo tamaño" para ciclos (argumento de Dirichlet)

En un ciclo con K pasos impares y N totales (mapa acelerado), Λ = N ln 2 − K ln 3 = Σ ln(1 + 1/(3xᵢ)), de donde
1/(3(e^Λ − 1)) ≤ n_min ≤ K/(3Λ). Por Dirichlet, los convergentes de log₂3 dan Λ < ln 2 / K para infinitos K, y ahí la
ventana admite n_min hasta ~K²/3. Así que **ninguna cota inferior de |2^N − 3^K| (Ellison, Baker/Rhin, abc,
Lang–Waldschmidt, Pillai) puede excluir ciclos de todo largo**: hace falta la aritmética de S mod (2^N − 3^K), no su tamaño.
- Chequeo: la fracción más simple N/K en (log₂3, log₂(3 + 1/V)) da K = 15 601 para V = 81 788 928 (exactamente nuestro
  `cycle_period_ge_15601`), N = 17 087 915 para V = 2^40 (Eliahou) y K = 72 057 431 991 para V = 2^68 y V = 2^71 (Hercher).
  Pasar de 2^68 a 2^71 no mejora esta cota.
- abc aplicado a 3^K + D = 2^N da D ≫ 2^{N(1−ε)}, más débil que Baker/Tijdeman. No hay ningún resultado publicado que
  deduzca "no hay ciclos" de abc (Kaneda, arXiv:1010.6206, lo intentó sin éxito).

## 2. Por qué se resolvieron los casos resueltos

Todo mapa tipo Collatz con convergencia probada para **toda** órbita tiene contracción, una **resonancia multiplicativa**
exacta o un tamaño no arquimediano sin acarreos. 3x+1 no tiene ninguna, porque 3^a ≠ 2^b.
- 𝔽₂[x] (Hicks–Mullen–Yucas–Zavislak 2008, doi:10.1080/00029890.2008.11920572): |x+1| = |x| para el grado, que no crece.
  Monks (arXiv:2508.10153): extendido a 𝔽₂[[q]] es **conjugado** al 3x+1 2-ádico; la diferencia es sólo el subconjunto
  invariante y que el grado es una función de Lyapunov.
- Mignosi (1995, doi:10.1006/jnth.1995.1125): T(n) = ⌈√2·n⌉ si n impar, n/2 si par: probado para β = √2 (β² = 2 entero),
  falso para β áureo y para todo Pisot/Salem (Brocco).
- Farkas (2005, entrada 31 de Lagarias arXiv:math/0608208): una variante con rama n/3 donde el 3 creado se cancela.
- Kohl (2008, doi:10.1142/S1793042108001237): un mapa RCWA sobreyectivo no inyectivo es "casi contractivo" sii algún
  σ con σ⁻¹fσ decreciente en |x|; bajo sus hipótesis σ no puede ser RCWA. Versión formal de "no hay potencial por clases".
- Busy Beaver: BB(5) (arXiv:2509.12337, Coq) no necesitó argumentos tipo Collatz; los lenguajes de cinta cerrados
  regulares son la clase local que ya sabemos que falla. Excepción: **WFAR** (autómatas con pesos y marcadores de fin), el
  único decisor no regular, que "ve" las dos puntas de la cinta. Antihydra (BB(6), wiki.bbchallenge.org/wiki/Antihydra) es
  una pregunta de paridad sobre **una** órbita de ⌊3n/2⌋ y sigue abierta.

## 3. Resultados puntuales en problemas vecinos

- **Senge–Straus (1973) / Stewart (1980)**: todo entero m tiene ≫ log log m / log log log m cifras no nulas entre base 2 y
  base 3 (Baker). Puntual y para todo m, pero controla ~log log bloques, y Collatz necesita ~0,63K términos 3^i 2^{aᵢ}.
  Sin mejoras del orden log log para enteros generales (Bugeaud–Kaneko 2018, Dimitrov–Howe arXiv:2105.06440).
- **Mahler 3/2**: g(x) = 3x/2 (par), (3x+1)/2 (impar); existe un número Z en [n, n+1) sii ningún g^k(n) ≡ 3 (mod 4).
  **Flatto–Lagarias–Pollington (1995, doi:10.4064/aa-70-2-125-147)**: para **todo** ξ > 0,
  limsup{ξ(p/q)^n} − liminf{ξ(p/q)^n} ≥ 1/p. **Akiyama–Frougny–Sakarovitch (2008, doi:10.1007/s11856-008-1056-4)**:
  numeración en base racional. Son teoremas "para toda órbita" de un mapa ×3/÷2, con combinatoria de expansiones; nadie
  los trasladó a 3x+1 (lo más cercano en forma: nuestras clases forzadas, `Forced.lean`).
- ×2×3 (Furstenberg, Rudolph, Host, Hochman–Shmerkin, Shmerkin/Wu 2019, BLMV 2009): la rigidez necesita **dos acciones que
  conmutan**; el Collatz 2-ádico es conjugado al shift completo, así que no hay rigidez. Despriorizado.
- Gelfond / Mauduit–Rivat / Maynard: puntual a lo largo de una sucesión fija pero promediado, y sólo ve cifras.

## 4. Literatura de Collatz 2019–2026

- **Rozier–Terracol**, "Paradoxical behavior in Collatz sequences", Discrete Math. 349 (2026) 115167, arXiv:2502.00948.
  Bloques de paridad "paradójicos" (la órbita termina arriba aunque 3^j/2^k < 1): 593 hasta largo 60, de 7 pares (j,q);
  ligados a la conjetura del tiempo de parada por coeficientes de Terras. Finitud: heurística. Puntual, compara tamaño real
  con 3^j/2^k y depende de la aproximación de log₂3 (no se traslada a 5x+1).
- Rozier, "Are the Collatz and abc conjectures related?", Exp. Math. (2025), arXiv:2306.15284.
- Siegel, tesis (arXiv:2412.02902): correspondencia (p,q)-ádica para ciclos; lo mismo en otro idioma, y él dice que la
  teoría de trascendencia actual no alcanza.
- Petojević–Tamura, arXiv:2611.39424 (nov. 2026): coalescencia "balanceada" de órbitas para mapas tipo Collatz con bases
  coprimas ℓ, m; probabilidad de no fundirse ≍ n^{-1/2}, y transferencia de densidad a primos. Probabilístico (vale "casi
  siempre"): no dice nada sobre una órbita concreta (F3 del filtro). Leído el 04/12 desde un resumen de Grok.
- Mazur (2026, anunciado en X, formalizado con agentes): fracción positiva de n < X llega a 1 en ≤ 10,46 ln n pasos; es la
  versión con reloj de M2 (`Collatz/Density.lean`). Refinamientos atribuidos a Kenny Lau / AxiomProver: sin fuente
  primaria verificada (resumen de Grok, 04/12).
- Eliahou–Verger-Gaugry, C. R. Math. 363 (2025), arXiv:2504.13716: base 3/2 y Collatz (exposición).
- Verger-Gaugry, arXiv:2611.14569: "ondas" de una órbita divergente y una ecuación de S-unidades (débil, vale para 5x+1).
- Dhiman–Pandey, arXiv:2601.12772: la relación de transición no es definible en aritmética de Büchi (confirma la barrera
  de autómatas, para todo q).
- Arthur Colle (PR #7 de github.com/arthurcolle/math.distributed.systems, nov. 2026): fusión de vecinos Θ(1/√k) y
  "→ 1 sii a = 3", en Lean; estadístico.
- Formalizaciones de ciclos: Merle (Lean 4, condicional; una de sus hipótesis no es un resultado publicado).
- Wirsching (LNM 1681, 1998; "On the problem of positive predecessor density in 3n+1 dynamics", DCDS 9 (2003)
  771–787): programa de densidad uniforme de predecesores (cercano a la "ventana" de la ronda 20, g2-s2–s4). Tavares,
  arXiv:2608.27617 (2026), dice probar sus Conjeturas 1 y 3; sin revisión. Agregado el 2026-12-11 (juez de literatura).
- Lagarias–Weiss (1992), Thm 2.4, y Kontorovich–Lagarias (arXiv:0910.1944), Thm 4.4 / Conj. 4.2: #{n ≤ x con excursión
  ≥ n^{2−α}} = x^{α(1−o(1))} en el modelo aleatorio; la "cuña KL–subidas" de la ronda 20 (g2-s5) necesitaría una
  versión determinista con ahorro de potencia, que no existe publicada.

## Candidatos (orden sugerido)

1. **FLP / AFS para el mapa de Mahler → Syracuse.** Única familia de teoremas "toda órbita" para un mapa ×3/÷2.
   Primera pregunta: ¿el argumento de FLP ("ninguna órbita se queda en una ventana corta") se reescribe para g y da
   "ninguna órbita de g se queda para siempre en la ventana W mod 2^k"? ¿Y para Syracuse?
2. **Paradójicas de Rozier–Terracol.** Enunciado puntual específico de 3 y 2. Formalizar la enumeración y la estructura de
   convergentes/medianteras de log₂3; la finitud como lema objetivo.
3. **WFAR con marcadores de fin.** Invariantes con pesos que distinguen palabras finitas de fantasmas 2-ádicos; calibrar
   con 𝔽₂[x], Mignosi √2, Farkas y Antihydra.
- Controles positivos: correr nuestras máquinas de potenciales/certificados sobre Farkas, Mignosi √2 y 𝔽₂[x]. Si no los
  certifican, son débiles en principio; si sí, qué rasgo del certificado no tiene análogo en 3x+1.
- Infraestructura Lean (aporte verificable, no prueba): Eliahou paramétrico "todo n < V llega a 1 ⇒ K ≥ q(V)" con cotas
  racionales certificadas de log₂3; Steiner (1-ciclos) con la cota de Rhin como hipótesis explícita.
- Banco de prueba: Antihydra. Una herramienta que no diga nada sobre esa única órbita no va a decir nada sobre Collatz.
