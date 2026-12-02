# Ronda 14: Flatto–Lagarias–Pollington y el mapa de Mahler → Syracuse (2026-12-02) — cerrada

**Origen.** Candidato 1 de `docs/prior_art_global.md`: los únicos teoremas "para toda órbita" de un mapa ×3/÷2.

**El mecanismo de FLP** (Acta Arith. 70 (1995) 125–147, doi:10.4064/aa-70-2-125-147; leído a través de Lu–Zheng,
arXiv:2603.16794, que lo reproduce con las técnicas de Dubickas; el PDF de IMPAN está detrás de una página anti-bots).
Para xₙ = ξ(p/q)ⁿ + η:
1. levantamiento lineal exacto xₙ₊₁ = (p/q)xₙ; la parte entera gₙ sigue un mapa tipo Collatz gₙ₊₁ = (p gₙ + sₙ)/q con
   sₙ = q⌊xₙ₊₁⌋ − p⌊xₙ⌋ entero y acotado (para 3/2 y η = 0, es el mapa g de Mahler);
2. la parte fraccionaria es una serie en los dígitos futuros: {xₙ} = Sₙ(q/p)/p con Sₙ(r) = Σᵢ sₙ₊ᵢ rⁱ;
3. sₙ no es ultimadamente periódica (Dubickas–Novikas), y Morse–Hedlund da, para todo largo, palabras aU y bU con a ≠ b;
4. de ahí, limsup − liminf de las partes fraccionarias ≥ 1/p. Lu–Zheng: (1 + r − r²)/p para −p/q, óptimo.
La fuerza "para toda órbita" es **combinatoria de palabras** sobre cualquier sucesión no periódica, más una **hipótesis de
ventana** (que las partes fraccionarias queden en un intervalo corto). La dinámica sólo entra en "no periódica". Y el
problema de Mahler (ventana [0, 1/2)) sigue abierto: la herramienta da 1/3.

**Traslado a Collatz (mapa acelerado).** Sea una órbita divergente nₖ con paridades εₖ y Mₖ = ∏_{j<k} 3^{εⱼ}/2 → ∞
(densidad de impares > log₃2). Entonces existe ξ = lim nₖ/Mₖ y vale exactamente

  nₖ + tₖ = ξ·Mₖ,   tₖ = Σ_{j≥k} εⱼ / (2 ∏_{i=k}^{j} 3^{εᵢ}/2),   tₖ₊₁ = (3^{εₖ} tₖ − εₖ)/2.

O sea: la órbita es la "parte entera" de una órbita real **lineal** xₖ₊₁ = (3^{εₖ}/2)xₖ (el levantamiento de FLP, con
multiplicador variable), y la corrección tₖ evoluciona por el **mapa 3x − 1** (el espejo de los ciclos negativos de 3x+1)
guiado por las paridades de nₖ. Chequeado numéricamente (identidad exacta en racionales; es una cuenta, no un teorema
profundo, y probablemente es conocida en alguna forma: Lagarias 1985 / Terras).

**Por qué no alcanza.** FLP saca la contradicción de la ventana. Una órbita divergente de Collatz no tiene ninguna ventana
que violar: la identidad vale para cualquier sucesión de paridades. Las hipótesis que podrían hacer de ventana ("la
órbita evita tal clase mod 2^k") son sobre restos, no sobre tamaño real, y Morse–Hedlund sólo actúa sobre las palabras de
paridad, que en ℤ₂ son libres. Es la misma pared: falta un enunciado sobre el tamaño real.

**Estado:** cerrada. Lo que queda: el levantamiento exacto con corrección por 3x−1 como lenguaje (puede servir para
escribir enunciados de tipo "ventana" sobre ξ), y la observación de que la herramienta FLP es combinatoria y no dinámica.
