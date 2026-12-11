| objeto \ argumento | pot | inv | mín | erg | dio | cont | cert | transf |
|---|---|---|---|---|---|---|---|---|
| orbita | ✗3 | · | ✗2 | ✗1 | **g1-t8** (r5) | ✗1 | **g1-s9** (r4) | **g1-t5** (r3) |
| arbol_inverso | · | · | **g1-i4** (r2) | · | ✗1 | · | **g1-s1** (r3) | · |
| ciclo | · | ✗1 | **g1-i5** (r3) | · | **g1-t7** (r4) | · | ✗1 | **g1-s6** (r5) |
| medida | · | · | · | **g1-s8** (r1) | · | ✗2 | ✗1 | · |
| extension | ✗1 | · | · | **g1-t10** (r0) | **g1-t2** (r3) | · | **g1-s7** (r3) | ✗2 |
| automata | ✗2 | ✗1 | · | **g1-t6** (r2) | **g1-t3** (r1) | · | ✗2 | **g1-t1** (r1) |
| logica | ✗1 | **g1-i6** (r0) | **g1-i8** (r4) | **g1-s3** (r2) | · | **g1-t9** (r2) | **g1-i1** (r2) | ✗1 |

Celdas con élite viva: 20/56; exploradas (vivas o muertas): 36/56.
`**id** (rN)` = élite viva y su rango de Pareto; `✗k` = k ideas muertas o cerradas; `·` = sin explorar.

## Frente de Pareto (rango 0)

| id | nombre | celda | frente | violas/avisos | nov/fals/ret | días |
|---|---|---|---|---|---|---|
| g1-i6 | Barrera de Skolem: ningún rango definible sólo con el producto | logica/invariante | ciclos+divergencia | 0/1 | 2/3/3 | 1 |
| g1-t10 | Ledrappier–Young por lugares: las órbitas divergentes son 3-ádicamente finas | extension/ergodico | divergencia | 0/2 | 1/3/1 | 0.5 |

## Muertas (con el testigo)

- g1-s2 Ley armónica para la densidad de cuencas de ciclos: [solidez:] La ley armónica falla con margen: en 3x+5 (n impares ≤ 2·10⁶, coprimos con d) el cociente densidad/Σ1/x vale 5,9 para el ciclo de mínimo 19 y 0,18 para el ciclo {1} (factor ≈ 33); en 3x+13 los cinco ciclos de largo 5 con Σ1/x ≈ 0,0121 (iguales hasta 10⁻⁴) tienen densidades de 0,020 a 0,047 (factor 2,3), lo que cumple el propio criterio de muerte.
- g1-s5 Potencial con singularidades en los ciclos negativos: [auto:F1] no usa el 3: el mismo argumento valdría para 5x+1, que tiene ciclos
- g1-s10 Normalidad de la palabra de paridad: [auto:F2] no usa tamaño ni signo: no separa los ciclos negativos ni sus sombras positivas
- g1-t4 Suma-producto en ⟨2⟩ mod p: no hay obstrucción local a ciclos: [solidez:] Es falso sin una cota de p en términos de A: S(w) toma a lo sumo C(A,k) valores, y hay primos p | 2^A − 3^k mayores que eso con ord_p(2) = p − 1. Ejemplos: k = 61, A = 97, p = 31282850202880064644204601069 > C(97,61) ≈ 5,1·10²⁶; también k = 63, A = 101 y k = 31, A = 51. Ahí la mayoría de las clases mod p no se alcanzan, para k tan grande como se quiera si D tiene un factor primo > 2^{0,95A}. BGK pide sumandos libres en H; acá la monotonía de los exponentes no 'quita sólo un factor polinomial'. Para salvarla: restringir a p ≤ 2^{cA} con c < H(log₃2) ≈ 0,95.
