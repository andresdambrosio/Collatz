"""El filtro: corre una idea candidata contra todos los adversarios y dice qué criterios viola.

Una candidata es de uno de dos tipos:

- tipo 'orbita': una propiedad P(sis, n) -> True / False / None (None = no se decidió con el presupuesto).
  La idea afirma "P(n) vale para todo entero n > 0 de 3x+1" y "P para todo n ⇒ la conclusión" (no hay ciclos,
  no hay divergencia, o ambas). Ejemplos: "Φ baja en ≤ B pasos", "la órbita visita la clase A", "la palabra de
  paridades cumple X".
- tipo 'ciclo': una prueba de exclusión E(sis, ciclo) -> True si la idea dice "este ciclo no puede existir".
  Se la corre sobre ciclos que **existen** (5x+1, negativos, 3x+d, C_k, y ciclos racionales positivos de 3x+1
  armados desde palabras al azar). Si excluye uno que existe sin declarar el ingrediente que lo separa, es
  insostenible.

La candidata declara sus `ingredientes` (qué usa su prueba): 'tres', 'signo', 'tamano', 'integralidad',
'largo_no_acotado', y si es 'por_clases' (potencial o regla por clases de restos) o tiene `radio` acotado.
El filtro compara lo que la idea declara usar con lo que los adversarios exigen.

Estados de cada hallazgo:
  REFUTADA  P falla en un entero positivo concreto (la idea es falsa tal cual).
  VIOLA     viola el criterio (P vale en un contraejemplo de otro sistema, o separa algo que lo que declara
            usar no puede separar, o es de una clase cerrada por un teorema).
  AVISO     no la mata, pero hay que tenerlo presente.
  OK        pasó esa prueba (a veces con "requiere X": la prueba de P tiene que usar X de verdad).

Importante: el filtro es **necesario, no suficiente**. Una reformulación de la conjetura (por ejemplo
"la excursión máxima es finita") pasa todas las pruebas computables. Ver Ideas/filtro_ideas.md.
"""
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Callable, Optional
import random

from .sistemas import Sistema, ciclo_racional
from . import adversarios as adv

INGREDIENTES = {'tres', 'signo', 'tamano', 'integralidad', 'largo_no_acotado'}

FUENTES = {
    'F1': "5x+1 tiene ciclos (13→33→83→13, 17→43→27→17 en Syracuse) y órbitas que crecen: LAB.md, 'Dos hechos'; "
          "Forge `divergent_dose_density`",
    'F2': "ciclos −1, −5, −17 y sus sombras: rondas 8, 10, 11 (rStation collatz_32 Cor. C); C_k: ronda 6/13",
    'F3': "casi todos ≠ todos: Tao 2019; ronda 9 (`collatz_iff_density_one` necesita M2 y deja una brecha exponencial)",
    'F4': "`Mixed.ball_ge`, `Mixed.no_bounded_descent` (Collatz/MixedPoint.lean, ronda 12)",
    'F5': "Kohl 2008 (no hay potencial por clases RCWA); ronda 10 (`two_base_exact`: déficit de 1 bit por paso impar)",
    'F6': "ciclos de 3x+d (Belaga–Mignotte); barrera de Dirichlet (docs/prior_art_global.md §1, "
          "`syracuse_cycle_length_ge_15601_farey`); S mod p uniforme (ronda 15); toda palabra periódica con "
          "2^A > 3^k es un ciclo racional positivo (Böhm–Sontacchi)",
    'F7': "ronda 15, Observación 3 (Ideas/anfitrion.md)",
}


@dataclass
class Candidata:
    nombre: str
    descripcion: str
    tipo: str                                   # 'orbita' | 'ciclo'
    frente: set                                 # {'ciclos'}, {'divergencia'} o ambos
    ingredientes: set
    prueba: Callable                            # P(sis, n) o E(sis, ciclo)
    alcance: str = 'todos'                      # 'todos' | 'casi_todos'
    radio: Optional[int] = None                 # largo acotado de camino (F4)
    por_clases: bool = False                    # potencial/regla por clases de restos (F5)
    resonancia: bool = False                    # necesita una resonancia multiplicativa exacta (F5)
    ronda: str = ""                             # dónde se probó antes (si se probó)
    nota: str = ""                              # lo que el filtro no ve (p. ej. "reformulación")

    def __post_init__(self):
        assert self.ingredientes <= INGREDIENTES, self.ingredientes - INGREDIENTES


@dataclass
class Hallazgo:
    criterio: str
    estado: str
    texto: str


def _aplica(cand: Candidata, o: adv.Objeto) -> bool:
    return o.frente == 'ambos' or o.frente in cand.frente


def _palabras_al_azar(n: int, kmax: int = 14, semilla: int = 7) -> list[adv.Objeto]:
    """Ciclos racionales positivos de 3x+1 desde palabras periódicas al azar con 2^A > 3^k (k ≥ 2).

    Cada uno es un ciclo entero de 3x+D (D = 2^A − 3^k, estados m = x·D): **existe**. Hay uno por palabra.
    """
    rnd = random.Random(semilla)
    out = []
    while len(out) < n:
        k = rnd.randint(2, kmax)
        A = rnd.randint(int(k * 1.585) + 1, int(k * 1.585) + 4)
        if 2 ** A <= 3 ** k:
            continue
        pos = sorted(rnd.sample(range(A), k))
        par = [1 if i in pos else 0 for i in range(A)]
        xs = ciclo_racional(par)
        D = 2 ** A - 3 ** k
        estados = [int(x * D) for x in xs]
        sis = Sistema(3, D, nombre=f"3x+{D}")
        if any(sis.paso(estados[i]) != estados[(i + 1) % A] for i in range(A)):
            raise AssertionError("ciclo racional mal armado")
        out.append(adv.Objeto(f"palabra al azar k={k}, A={A}", sis, estados, 'contra', 'ciclos', 'F6',
                              'integralidad', "ciclo racional positivo", es_ciclo=True))
    return out


def correr(cand: Candidata, objs: Optional[list] = None, n_palabras: int = 200) -> list[Hallazgo]:
    objs = objs if objs is not None else adv.construir(rapido=True)
    H: list[Hallazgo] = []
    ing = cand.ingredientes

    if cand.tipo == 'orbita':
        fallo_muestra, fallo_ralo = 0, []
        for o in objs:
            if not _aplica(cand, o):
                continue
            vals = [cand.prueba(o.sistema, n) for n in o.puntos]
            malos = [n for n, v in zip(o.puntos, vals) if v is False]
            nones = sum(v is None for v in vals)
            if o.tipo == 'muestra':
                fallo_muestra += len(malos)
                if malos:
                    H.append(Hallazgo('F3', 'REFUTADA', f"falla en {len(malos)}/{len(o.puntos)} de {o.nombre}, "
                                                       f"p. ej. n = {malos[0]}"))
            elif o.tipo == 'verdad':
                if malos:
                    fallo_ralo.append(o.nombre)
                    H.append(Hallazgo(o.criterio, 'REFUTADA', f"falla en {o.nombre}: n = {malos[0]} ({o.nota})"))
                elif nones:
                    H.append(Hallazgo(o.criterio, 'AVISO', f"sin decidir en {nones} puntos de {o.nombre}"))
            elif o.tipo == 'contra':
                if o.criterio == 'F7' or o.sistema.nombre.startswith('C_3'):
                    frac = sum(v is True for v in vals) / len(vals)
                    if o.criterio == 'F7' and 'integralidad' not in ing and frac == 1:
                        H.append(Hallazgo('F7', 'AVISO', f"P vale igual en {o.nombre}: el argumento no ve d"))
                    elif o.sistema.nombre.startswith('C_3'):
                        H.append(Hallazgo('F2', 'AVISO', f"P vale en {frac:.0%} de {o.nombre} (información)"))
                    continue
                if all(v is True for v in vals) and o.ingrediente in ing:
                    H.append(Hallazgo(o.criterio, 'OK', f"P vale en todo el {o.nombre}: la implicación "
                                                       f"P ⇒ conclusión tiene que usar '{o.ingrediente}'"))
                elif all(v is True for v in vals):
                    H.append(Hallazgo(o.criterio, 'VIOLA', f"P vale en todo el {o.nombre}: no lo excluye"))
                elif malos and o.ingrediente not in ing:
                    H.append(Hallazgo(o.criterio, 'VIOLA',
                                      f"P falla en {o.nombre} (n = {malos[0]}), pero la idea no declara "
                                      f"'{o.ingrediente}': su prueba no puede ver la diferencia"))
                elif malos:
                    H.append(Hallazgo(o.criterio, 'OK', f"excluye {o.nombre}; requiere '{o.ingrediente}'"))
                else:
                    H.append(Hallazgo(o.criterio, 'AVISO', f"sin decidir en {o.nombre}"))
        if fallo_ralo and fallo_muestra == 0:
            H.append(Hallazgo('F3', 'VIOLA', "vale en la muestra al azar y falla en objetos ralos: "
                                             + ", ".join(fallo_ralo[:3])))

    elif cand.tipo == 'ciclo':
        ciclos = [o for o in objs if o.es_ciclo] + _palabras_al_azar(n_palabras)
        excl_azar = 0
        for o in ciclos:
            r = cand.prueba(o.sistema, o.puntos)
            if o.nombre.startswith("palabra al azar"):
                excl_azar += bool(r)
                if r and 'integralidad' not in ing:
                    H.append(Hallazgo('F6', 'VIOLA', f"excluye {o.nombre} ({o.sistema}), que existe: insostenible "
                                                    "sin integralidad"))
                continue
            if r and o.ingrediente not in ing:
                H.append(Hallazgo(o.criterio, 'VIOLA', f"excluye el {o.nombre}, que existe, sin declarar "
                                                       f"'{o.ingrediente}': insostenible"))
            elif r:
                H.append(Hallazgo(o.criterio, 'OK', f"excluye el {o.nombre} usando '{o.ingrediente}'"))
        H.append(Hallazgo('F6', 'AVISO', f"excluye {excl_azar}/{n_palabras} ciclos racionales positivos al azar "
                                         "(todos existen)"))
    else:
        raise ValueError(cand.tipo)

    # ---- criterios estructurales (declarativos, con su teorema o fuente) ----
    if 'tres' not in ing:
        H.append(Hallazgo('F1', 'VIOLA', "no declara usar el 3: nada la separa de 5x+1"))
    if not ({'tamano', 'signo'} & ing):
        H.append(Hallazgo('F2', 'VIOLA', "no usa tamaño ni signo: no separa los positivos de −1, −5, −17"))
    if cand.alcance != 'todos':
        H.append(Hallazgo('F3', 'VIOLA', "habla de casi todas las órbitas"))
    if cand.radio is not None:
        H.append(Hallazgo('F4', 'VIOLA', f"radio acotado {cand.radio}: Mixed.no_bounded_descent"))
    elif 'largo_no_acotado' not in ing:
        H.append(Hallazgo('F4', 'AVISO', "no declara caminos de largo no acotado"))
    if cand.por_clases:
        H.append(Hallazgo('F5', 'VIOLA', "potencial o regla por clases de restos (Kohl 2008; ronda 10)"))
    if cand.resonancia:
        H.append(Hallazgo('F5', 'VIOLA', "necesita una resonancia multiplicativa exacta: 3^a ≠ 2^b"))
    if 'ciclos' in cand.frente and 'integralidad' not in ing:
        H.append(Hallazgo('F6', 'VIOLA', "ciclos sin integralidad: toda palabra periódica con 2^A > 3^k es un "
                                         "ciclo racional positivo, así que no excluye nada"))
    if 'divergencia' in cand.frente and 'integralidad' not in ing:
        H.append(Hallazgo('F7', 'AVISO', "divergencia sin integralidad: probaría lo mismo para todo 3x+d"))
    return H


def violados(H: list[Hallazgo]) -> list[str]:
    return sorted({h.criterio for h in H if h.estado in ('VIOLA', 'REFUTADA')})


def informe(cand: Candidata, H: list[Hallazgo], detalle: bool = True) -> str:
    v = violados(H)
    lin = [f"== {cand.nombre} ==", f"   {cand.descripcion}",
           f"   ingredientes declarados: {sorted(cand.ingredientes) or '—'}",
           f"   criterios violados: {', '.join(v) if v else 'ninguno'}"
           + ("  [REFUTADA]" if any(h.estado == 'REFUTADA' for h in H) else "")]
    if cand.ronda:
        lin.insert(2, f"   antecedente: {cand.ronda}")
    if cand.nota:
        lin.append(f"   NOTA: {cand.nota}")
    if detalle:
        # agrupar hallazgos con el mismo molde (mismo criterio, estado y comienzo de texto)
        grupos: dict = {}
        for h in H:
            grupos.setdefault((h.criterio, h.estado, h.texto[:22]), []).append(h)
        for clave in sorted(grupos):
            g = grupos[clave]
            extra = f"  (+{len(g) - 1} parecidos)" if len(g) > 1 else ""
            lin.append(f"   {g[0].criterio} {g[0].estado:8s} {g[0].texto}{extra}")
    return "\n".join(lin)
