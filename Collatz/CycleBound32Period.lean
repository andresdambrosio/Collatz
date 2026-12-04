import Collatz.CycleBound32
import Collatz.CycleBound.Final

/-!
# Período ≥ 79 335 para el mapa clásico (con `native_decide`)

Versión para `T` de la raíz de `Collatz.syracuse_cycle_length_ge_79335`. Depende del axioma auxiliar de
`native_decide` (ver `Collatz/CycleBound32.lean`); la cota incondicional en el kernel sigue siendo
`cycle_period_ge_15601`.
-/

/-- **Todo ciclo no trivial de `T` tiene período al menos 79 335** (descenso hasta `2^32` verificado con
`native_decide`). -/
theorem cycle_period_ge_79335 {n p : ℕ} (hn : n ≥ 1) (hp : p ≥ 1) (h : iter p n = n)
    (hnt : ¬ InTrivialCycle n) : 79335 ≤ p :=
  cycle_period_ge_of (fun hm hk h' hne => Collatz.syracuse_cycle_length_ge_79335 hm hk h' hne)
    hn hp h hnt
