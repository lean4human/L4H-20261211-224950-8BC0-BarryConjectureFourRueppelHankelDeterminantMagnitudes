import Mathlib

def wishpool_target_prop : Prop :=
  let coefficient : ℕ → ℤ := fun index =>
    if index = 0 then 1
    else if index = 1 then -1
    else if index ∈ (Finset.range index).image (fun k => (2 : ℕ) ^ (k + 1)) then 1
    else 0
  let digitChanges : ℕ → ℕ := fun n =>
    if n = 0 then 1
    else ((Finset.range n).filter fun j =>
      (2 : ℕ) ^ (j + 1) ≤ n ∧ (n / 2 ^ j) % 2 ≠ (n / 2 ^ (j + 1)) % 2).card
  ∀ n : ℕ,
    Int.natAbs ((Matrix.of fun i j : Fin (n + 1) => coefficient (i.val + j.val)).det) =
      digitChanges n
