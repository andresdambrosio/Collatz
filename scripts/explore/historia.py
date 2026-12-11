"""Generación 0, parte histórica: las rondas 1–19 como ideas cerradas, con lo que dejaron.

python3 -m scripts.explore.historia   (agrega las que falten a data/poblacion.json)
"""
from __future__ import annotations
from .genoma import nueva
from .jueces import juzgar
from .seleccion import cargar, guardar


def H(i, nombre, objeto, argumento, frente, ingredientes, afirmacion, retorno, fuente, puente='no_necesita',
      mecanismo='', tipo='enfoque', **banderas):
    b = {'por_clases': False, 'radio': None, 'uniforme_afin': False}
    b.update(banderas)
    return nueva(id=i, nombre=nombre, objeto=objeto, argumento=argumento, frente=frente,
                 ingredientes=ingredientes, afirmacion=afirmacion, retorno_parcial=retorno, fuente=fuente,
                 puente=puente, mecanismo_puente=mecanismo, banderas=b, estado='cerrada', operador='historia', tipo=tipo,
                 puntajes={'novedad': 0, 'falsable': 3, 'retorno': 0, 'costo_dias': 0})


HISTORIA = [
    H('h01', "Terminación del SRS de Yolcu–Aaronson–Heule", 'automata', 'certificado', ['ciclos', 'divergencia'],
      ['tres', 'tamano', 'integralidad', 'multiplicacion'],
      "Collatz ⟺ terminación de un sistema de reescritura; buscar interpretaciones matriciales.",
      "En Lean: collatz_iff_terminates, los 11 subsistemas terminan, Farkas; el sistema entero no cede.",
      "Fase 4; Collatz/Rewriting/"),
    H('h02', "Clases forzadas y certificado de deriva", 'medida', 'certificado', ['ciclos', 'divergencia'],
      ['tres', 'tamano', 'integralidad'],
      "Toda órbita que no llega a 1 pasa por una clase A mod 2^m; certificado entero de deriva.",
      "Cert.forced y 24 instancias en Lean; no cierra: el certificado es por clases.",
      "Collatz/Forced.lean", por_clases=True),
    H('h03', "Potenciales locales sobre la escalera de acarreos C_k", 'automata', 'potencial',
      ['ciclos', 'divergencia'], ['tres', 'integralidad'],
      "Un potencial que lee una ventana finita de dígitos baja en C_k y sube a Collatz.",
      "LP exacto: no existe potencial local; C_k tienen ciclos espurios.", "ronda 6, Ideas/acarreos.md",
      radio=8),
    H('h04', "Obstrucción por logaritmo discreto para ciclos", 'ciclo', 'diofantico', ['ciclos'],
      ['tres', 'integralidad', 'multiplicacion'],
      "Restricciones de orden multiplicativo de 2 mod primos sobre los ciclos.",
      "Colapsa en lo ya sabido (Hercher m ≥ 92).", "LAB.md ronda 4"),
    H('h05', "Densidad 1 de los que llegan a 1 ⟺ Collatz", 'medida', 'conteo', ['ciclos', 'divergencia'],
      ['tres', 'tamano', 'integralidad'],
      "Collatz ⟺ densidad natural 1 de los que llegan a 1, con densidad positiva de predecesores.",
      "collatz_iff_density_one en Lean, condicional a PredDensity (M2); brecha exponencial.",
      "ronda 9, Collatz/Density.lean", puente='casi_todos_a_todos',
      mecanismo="predecesores con densidad positiva (hipótesis M2)"),
    H('h06', "Potenciales en dos bases", 'automata', 'potencial', ['ciclos', 'divergencia'],
      ['tres', 'integralidad'],
      "Un potencial que lee base 2 y base 3 a la vez baja en cada paso.",
      "Déficit exacto de 1 bit por paso impar, igual que con una base; −1 es punto fijo en ℤ₂ y ℤ₃.",
      "ronda 10, scripts/two_base_exact.py", por_clases=True),
    H('h07', "Potenciales no locales: excursión futura", 'orbita', 'potencial', ['divergencia'],
      ['tres', 'tamano', 'integralidad', 'largo_no_acotado', 'multiplicacion'],
      "Potencial definido por la excursión futura de la órbita.",
      "Equivale a la mitad de la conjetura (reformulación).", "ronda 11A", puente='reduccion'),
    H('h08', "Dinámica holomorfa de extensiones enteras", 'extension', 'transferencia', ['ciclos', 'divergencia'],
      ['tres', 'tamano'],
      "Usar Julia/Fatou de una extensión entera de Collatz (Letherman–Schleicher–Wood).",
      "La extensión no distingue 3x+1 de 5x+1.", "ronda 11B", puente='reduccion'),
    H('h09', "Inducción reforzada y descenso de radio acotado", 'orbita', 'minimo_contraejemplo',
      ['ciclos', 'divergencia'], ['tres', 'tamano', 'integralidad'],
      "Todo n tiene algo menor a distancia ≤ R en el grafo de T.",
      "Barrera del punto mixto en Lean: Mixed.no_bounded_descent.", "rondas 11C y 12", radio=40),
    H('h10', "Promediar sobre la familia 3x+a", 'medida', 'ergodico', ['ciclos', 'divergencia'],
      ['tamano'],
      "Probar algo en promedio sobre a y especializar a a = 1.", "El promedio diluye a = 1.", "ronda 11D"),
    H('h11', "C_3 por dentro: crecimiento de la cabeza", 'automata', 'invariante', ['divergencia'],
      ['tres', 'integralidad', 'largo_no_acotado'],
      "Un juguete con el ingrediente que falta (acarreo) tiene cabeza que decrece.",
      "G(t) = ⌈3t/2⌉: no hay t₀ con G(t₀) < t₀; la misma pared.", "ronda 13, Ideas/acarreos.md"),
    H('h12', "Flatto–Lagarias–Pollington / Mahler 3/2 → Syracuse", 'extension', 'transferencia', ['divergencia'],
      ['tres', 'tamano', 'integralidad'],
      "Levantar la órbita a ξ(3/2)^n y usar ventanas de FLP.",
      "Levantamiento n_k + t_k = ξM_k, pero sin ventana que violar.", "ronda 14, Ideas/flp_mahler.md"),
    H('h13', "El anfitrión del contraejemplo", 'orbita', 'minimo_contraejemplo', ['ciclos', 'divergencia'],
      ['tres', 'signo', 'integralidad'],
      "Un contraejemplo fuerza clases y pares que chocan.",
      "Sin pares que choquen; 19/25 clases forzadas usan integralidad.", "ronda 15, Ideas/anfitrion.md"),
    H('h14', "Rigidez de palabras de ciclo", 'ciclo', 'invariante', ['ciclos'], ['tres', 'integralidad'],
      "Las palabras de paridad de ciclos son rígidas.", "Es la barrera de Dirichlet otra vez.",
      "ronda 16, Ideas/rigidez_ciclos.md"),
    H('h15', "Antihydra como banco de prueba", 'logica', 'certificado', ['divergencia'],
      ['tamano', 'integralidad'],
      "Técnicas que no prueban Antihydra (BB(6)) no pueden probar Collatz.",
      "Banco útil; ninguna técnica pasa.", "ronda 16, Ideas/antihydra.md", tipo='juguete'),
    H('h16', "Bloques paradójicos de Rozier–Terracol", 'orbita', 'conteo', ['ciclos', 'divergencia'],
      ['tres', 'tamano', 'integralidad', 'largo_no_acotado'],
      "Finitud de los paradójicos.",
      "Sándwich por bloques en Lean; los 593 son todos para j ≤ 970; sin vía nueva.",
      "ronda 17, Collatz/Paradoxical.lean"),
    H('h17', "Certificados con marcadores de fin", 'automata', 'certificado', ['divergencia'],
      ['tres', 'integralidad'],
      "Certificados de terminación con marcadores leen la parada como serie racional.",
      "Ni siquiera certifica el control 𝔽₂[x]; Hankel ~φ^m.", "ronda 18, Ideas/certificados_marcadores.md"),
    H('h18', "Función de rango en Presburger", 'logica', 'potencial', ['ciclos', 'divergencia'],
      ['tres', 'tamano', 'integralidad'],
      "Una función de rango lineal por clases (cualquier módulo) baja en cada paso.",
      "Barrera en Lean: no_presburger_ranking.", "ronda 18, Collatz/Presburger.lean", tipo='barrera'),
    H('h19', "Método uniforme para funciones afines por tramos", 'logica', 'transferencia',
      ['ciclos', 'divergencia'], ['tamano', 'integralidad'],
      "Un método que decida 'toda órbita llega a 1' para la familia de Conway.",
      "Π₂-completo (Kurtz–Simon) en Lean.", "Collatz/KurtzSimonPi2.lean", tipo='barrera', uniforme_afin=True),
    H('h20', "Ciclos por tramos + Laurent", 'ciclo', 'diofantico', ['ciclos'],
      ['tres', 'tamano', 'integralidad', 'multiplicacion'],
      "Identidad por tramos + integralidad + LP + Laurent excluyen m-ciclos.",
      "Sin m-ciclos para m ≤ 3 (Lean), m ≤ 6 al alcance; sólo ciclos.", "rondas 18–19, ThreeCycle/LaurentCor"),
    H('h21', "Terras / Korec: casi todos descienden", 'medida', 'conteo', ['divergencia'],
      ['tres', 'tamano', 'integralidad'],
      "Los n que nunca bajan de sí mismos tienen densidad 0.",
      "tendsto_nonDesc y Korec en Lean; el puente a todos no existe.", "Collatz/Terras.lean",
      puente='casi_todos_a_todos', mecanismo="ninguno conocido"),
    H('h22', "Cotas de período de ciclos por cómputo", 'ciclo', 'certificado', ['ciclos'],
      ['tres', 'tamano', 'integralidad'],
      "Descenso verificado hasta N + Eliahou ⇒ período ≥ f(N).",
      "15 601 (kernel), 190 537 (native_decide); el próximo salto cuesta 57×.", "Fase 3b",
      puente='finito_a_infinito', mecanismo="Eliahou / Farey"),
]


def main():
    pob = cargar()
    ids = {d['id'] for d in pob}
    nuevas = [d for d in HISTORIA if d['id'] not in ids]
    for d in nuevas:
        juzgar(d)
    guardar(pob + nuevas)
    print(f"agregadas {len(nuevas)} ideas históricas")


if __name__ == '__main__':
    main()
