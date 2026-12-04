import Collatz.Forge.Basic

/-!
# Bloques paradójicos: el sándwich de Eliahou para bloques (ronda 17)

Mapa acelerado `Collatz.T`. Un bloque `(n, k)` con `j` pasos impares es **paradójico** (Rozier–Terracol,
arXiv:2502.00948) si `3^j < 2^k` pero `T^k(n) ≥ n`: el multiplicador es menor que 1 y sin embargo la órbita termina
arriba. Lo que lo permite es el `+1` de los pasos impares: `T^k(n)/n = (3^j/2^k) ∏ (1 + 1/(3 yᵢ))`, con `yᵢ` los valores
impares del bloque. Si todos los `yᵢ` fueran grandes, el producto no alcanzaría.

* `two_pow_mul_le`: si todo impar del bloque es `≥ Y` (con `Y ≥ 1`), entonces
  `2^k · Y^j · T^k(n) ≤ (3Y+1)^j · n`.
* `exists_small_of_paradoxical`: si además `T^k(n) ≥ n > 0` y `(3Y+1)^j < 2^k · Y^j`, algún impar del bloque es `< Y`,
  y el final del bloque está en la órbita de ese impar: `n ≤ T^(k-i)(yᵢ)`.

Consecuencia (computada en `scripts/paradoxical_all.c`, no en Lean): todo bloque paradójico de tipo `(j,k)` tiene
`n ≤ máx` de las órbitas de los impares `< C_{jk}`, con `C_{jk} ≈ j/(3 δ ln 2)`, `δ = k − j log₂ 3`. Con eso la lista de
los 593 bloques es completa para `j ≤ 970` (ver `Ideas/paradojicos.md`).
-/

namespace Paradoxical

open Collatz

/-- Cantidad de pasos impares entre los primeros `k` de la órbita de `n`. -/
def oddCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCount n k + if T^[k] n % 2 = 1 then 1 else 0

/-- Un paso: `2 · Y^ε · T y ≤ (3Y+1)^ε · y`, con `ε = 1` si `y` es impar (y entonces `Y ≤ y`). -/
lemma step_le {y Y : ℕ} (hodd : y % 2 = 1 → Y ≤ y) :
    2 * Y ^ (if y % 2 = 1 then 1 else 0) * T y ≤ (3 * Y + 1) ^ (if y % 2 = 1 then 1 else 0) * y := by
  by_cases h : y % 2 = 1
  · have hY := hodd h
    simp only [h, if_true, pow_one]
    rw [T_of_odd h]
    have h2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
    calc 2 * Y * ((3 * y + 1) / 2) = Y * (3 * y + 1) := by rw [mul_comm 2 Y, mul_assoc, h2]
      _ ≤ (3 * Y + 1) * y := by nlinarith
  · have h0 : y % 2 = 0 := by omega
    simp only [h, if_false, pow_zero, mul_one, one_mul]
    rw [T_of_even h0]
    omega

/-- **Sándwich por bloques.** Si todos los valores impares de los primeros `k` pasos son `≥ Y`, entonces
`2^k · Y^j · T^k(n) ≤ (3Y+1)^j · n`, con `j = oddCount n k`. -/
theorem two_pow_mul_le (n Y : ℕ) :
    ∀ k, (∀ i < k, T^[i] n % 2 = 1 → Y ≤ T^[i] n) →
      2 ^ k * Y ^ oddCount n k * T^[k] n ≤ (3 * Y + 1) ^ oddCount n k * n
  | 0, _ => by simp [oddCount]
  | k + 1, h => by
    have ih := two_pow_mul_le n Y k (fun i hi => h i (by omega))
    have hs := step_le (y := T^[k] n) (Y := Y) (h k (by omega))
    rw [Function.iterate_succ_apply']
    simp only [oddCount, pow_add, pow_succ]
    set e := if T^[k] n % 2 = 1 then 1 else 0
    set y := T^[k] n
    -- 2^k·2 · Y^j·Y^e · T y ≤ 2^k · Y^j · ((3Y+1)^e · y) ≤ (3Y+1)^e · (3Y+1)^j · n
    calc 2 ^ k * 2 * (Y ^ oddCount n k * Y ^ e) * T y
        = (2 ^ k * Y ^ oddCount n k) * (2 * Y ^ e * T y) := by ring
      _ ≤ (2 ^ k * Y ^ oddCount n k) * ((3 * Y + 1) ^ e * y) := Nat.mul_le_mul_left _ hs
      _ = (3 * Y + 1) ^ e * (2 ^ k * Y ^ oddCount n k * y) := by ring
      _ ≤ (3 * Y + 1) ^ e * ((3 * Y + 1) ^ oddCount n k * n) := Nat.mul_le_mul_left _ ih
      _ = (3 * Y + 1) ^ oddCount n k * (3 * Y + 1) ^ e * n := by ring

/-- **Los bloques paradójicos pasan cerca de números chicos.** Si `n ≤ T^k(n)` con `0 < n`, y
`(3Y+1)^j < 2^k · Y^j` (con `j` la cantidad de impares del bloque), entonces algún valor impar del bloque es `< Y`, y
el final del bloque está en su órbita: `n ≤ T^(k-i)(T^i n)`. -/
theorem exists_small_of_paradoxical {n k Y : ℕ} (hn : 0 < n) (hpar : n ≤ T^[k] n)
    (hY : (3 * Y + 1) ^ oddCount n k < 2 ^ k * Y ^ oddCount n k) :
    ∃ i < k, T^[i] n % 2 = 1 ∧ T^[i] n < Y ∧ n ≤ T^[k - i] (T^[i] n) := by
  by_contra hne
  push Not at hne
  have hall : ∀ i < k, T^[i] n % 2 = 1 → Y ≤ T^[i] n := by
    intro i hi hodd
    by_contra hlt
    push Not at hlt
    have := hne i hi hodd hlt
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le] at this
    omega
  have hle := two_pow_mul_le n Y k hall
  -- 2^k Y^j n ≤ 2^k Y^j T^k n ≤ (3Y+1)^j n < 2^k Y^j n
  have h1 : 2 ^ k * Y ^ oddCount n k * n ≤ 2 ^ k * Y ^ oddCount n k * T^[k] n :=
    Nat.mul_le_mul_left _ hpar
  have h2 : (3 * Y + 1) ^ oddCount n k * n < 2 ^ k * Y ^ oddCount n k * n :=
    Nat.mul_lt_mul_of_pos_right hY hn
  omega

end Paradoxical
