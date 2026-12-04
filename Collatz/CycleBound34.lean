import Collatz.CycleBound34.Part3

/-!
# Ciclos: período ≥ 190 537 (descenso verificado hasta 2^34 con `native_decide`)

Como `Collatz/CycleBound32.lean`, con `Q = 2^14`: todo impar `1 < n < 2^34` desciende bajo `T`. El chequeo usa
`native_decide` (axiomas auxiliares de las cuatro partes). Certificado de Farey (`scripts/eliahou_cert.py 2**34`):
`176251/111202 < log₂ 3 < log₂(3 + 1/2^34) < 125743/79335`, `111202 + 79335 = 190537`.
-/

namespace Collatz

theorem cb34_residues : ∀ r, r < 2 ^ 20 → r % 2 = 1 → residueOK 20 16384 1000 r = true := by
  intro r hr hodd
  have hc : r / 262144 < 4 := by omega
  obtain h | h | h | h : r / 262144 = 0 ∨ r / 262144 = 1 ∨ r / 262144 = 2 ∨ r / 262144 = 3 := by omega
  · exact blockOK_mem cb34_part_0 (by omega) (by omega) (by omega)
  · exact blockOK_mem cb34_part_1 (by omega) (by omega) (by omega)
  · exact blockOK_mem cb34_part_2 (by omega) (by omega) (by omega)
  · exact blockOK_mem cb34_part_3 (by omega) (by omega) (by omega)

theorem descendsBelow_2_34 : DescendsBelow (2 ^ 34) := by
  have h := descendsBelow_of_T (descendsT_of_residueOK (by norm_num) cb34_residues)
  simpa using h

/-- **Todo ciclo no trivial de Syracuse tiene al menos 190 537 pasos impares** (con `native_decide`). -/
theorem syracuse_cycle_length_ge_190537 {n k : ℕ} (hn : n % 2 = 1) (hk : 0 < k)
    (h : syracuse^[k] n = n) (hne : n ≠ 1) : 190537 ≤ k :=
  syracuse_cycle_ge_of_farey (M := 2 ^ 34) (p := 176251) (q := 111202) (P := 125743) (Q := 79335)
    (by norm_num) descendsBelow_2_34 (by norm_num) (by norm_num [su, sv, eps]) (by norm_num [su, sv, eps])
    hn hk h hne

end Collatz
