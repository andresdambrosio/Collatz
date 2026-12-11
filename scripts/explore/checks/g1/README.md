# Chequeos de la generación 1 (ronda 20)

Scripts de los jueces adversarios (solidez) y del generador de transferencias. Cada uno corre en minutos.
Uno por idea: `i2_*`, `i9_*` (LP infactibles, Farkas), `i6_chains.py` (cadenas L_{i+1} = (3L_i+1)/2 con dos primos),
`s2_basins.py` (ley armónica, refutada), `s3_*` (deriva de kstep), `s7_f2x.py` (𝔽₂[x]), `t1_liouville.py`, `chk_t1.py`
(cota 2^q < (n+1)(3/2)^k), `t3_sturm.py`, `t4_count.py` (contraejemplo p | 2^97 − 3^61), `t5_tempered.py`.
Correr desde esta carpeta: `cd scripts/explore/checks/g1 && python3 t1_liouville.py`.
