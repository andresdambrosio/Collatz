import Collatz.CycleBound34.Part0

/-! Descenso hasta 2^34, residuos impares mod 2^20 en [262145, 262145 + 2^18), chequeados con `native_decide`
(ver `Collatz/CycleBound34.lean`). Encadenado con las otras partes para que `lake` compile de a una. -/

namespace Collatz

set_option maxHeartbeats 0 in
theorem cb34_part_1 : blockOK 20 16384 1000 262145 131072 = true := by
  native_decide

end Collatz
