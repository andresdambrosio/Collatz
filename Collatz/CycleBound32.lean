import Collatz.EliahouBounds

/-!
# Ciclos: período ≥ 79 335 (descenso verificado hasta 2^32 con `native_decide`)

**Ojo con la confianza.** A diferencia de `cycle_period_ge_15601` (kernel, `decide +kernel`), acá el chequeo de que todo
impar `1 < n < 2^32` desciende bajo `T` se hace con `native_decide`: lo evalúa código compilado, no el kernel. El
teorema depende del axioma auxiliar que genera `native_decide` (`Lean.ofReduceBool`), además de los tres estándar.

Criba: residuos impares mod `2^20` (`residueOK 20 4096 1000`): o la clase desciende simbólicamente en ≤ 21 pasos, o
se chequea cada `n = 2^20 q + r` con `q < 4096` (27 329 residuos sobreviven, ~1,1·10⁸ números).

Certificado de Farey (`scripts/eliahou_cert.py 2**32`): `50508/31867 < log₂ 3 < log₂(3 + 1/2^32) < 75235/47468`,
`31867 + 47468 = 79335`.
-/

namespace Collatz

set_option maxHeartbeats 0 in
theorem residues_2_32 : (List.range' 1 (2 ^ 19) 2).all (residueOK 20 4096 1000) = true := by
  native_decide

theorem descendsBelow_2_32 : DescendsBelow (2 ^ 32) := by
  have h := descendsBelow_of_T (descendsT_of_residueOK (j := 20) (Q := 4096) (fuel := 1000) (by norm_num)
    (fun r hr hodd => by
      have := residues_2_32
      simp only [List.all_eq_true, List.mem_range'] at this
      exact this r ⟨(r - 1) / 2, by omega, by omega⟩))
  simpa using h

/-- **Todo ciclo no trivial de Syracuse tiene al menos 79 335 pasos impares** (con `native_decide`). -/
theorem syracuse_cycle_length_ge_79335 {n k : ℕ} (hn : n % 2 = 1) (hk : 0 < k)
    (h : syracuse^[k] n = n) (hne : n ≠ 1) : 79335 ≤ k :=
  syracuse_cycle_ge_of_farey (M := 2 ^ 32) (p := 50508) (q := 31867) (P := 75235) (Q := 47468)
    (by norm_num) descendsBelow_2_32 (by norm_num) (by norm_num [su, sv, eps]) (by norm_num [su, sv, eps])
    hn hk h hne

end Collatz
