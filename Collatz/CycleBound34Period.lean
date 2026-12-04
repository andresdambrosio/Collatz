import Collatz.CycleBound34
import Collatz.CycleBound.Final

/-!
# Período ≥ 190 537 para el mapa clásico (con `native_decide`)

Versión para `T` de la raíz de `Collatz.syracuse_cycle_length_ge_190537`. Depende de los axiomas auxiliares de
`native_decide` de `Collatz/CycleBound34/Part*.lean` (~3,9 h y ~5,7 GB al compilar desde cero). La cota de kernel sigue
siendo `cycle_period_ge_15601`.
-/

/-- **Todo ciclo no trivial de `T` tiene período al menos 190 537** (descenso hasta `2^34` con `native_decide`). -/
theorem cycle_period_ge_190537 {n p : ℕ} (hn : n ≥ 1) (hp : p ≥ 1) (h : iter p n = n)
    (hnt : ¬ InTrivialCycle n) : 190537 ≤ p :=
  cycle_period_ge_of (fun hm hk h' hne => Collatz.syracuse_cycle_length_ge_190537 hm hk h' hne)
    hn hp h hnt
