import Target
import Mathlib

/-!
Barry's Conjecture Four on Rueppel Hankel Determinant Magnitudes.

Proof outline:
1. Let b(0) = 1 and b(k + 1) = r(k), where r(k) = [k + 1 is a power of 2] is the
   Rueppel sequence. Conjugating the (n + 1) x (n + 1) Hankel matrix of Target's
   coefficient sequence by diag((-1)^i) yields the Hankel matrix B(n + 1) of b
   with the same determinant.
2. Splitting rows and columns of the shifted Rueppel Hankel matrices S1, S2, S3
   into even and odd indices gives exact formulas:
   S1(m) = (-1)^(m / 2), S2(m)^2 = 1, S2(m) = S1((m + 1) / 2) * S2(m / 2),
   S3(2k) = (-1)^k, and S3(2k + 1) = 0.
3. Splitting B(n + 1) into even and odd indices yields a block matrix whose
   off-diagonal blocks are rank-1 corner matrices; expanding row 0 gives
   bDet(2m + 1) = bDet(m + 1) * S1(m) - S2(m) * S3(m - 1) for m >= 1, and
   bDet(2m + 2) = bDet(m + 1) * S1(m + 1) - S2(m) * S3(m) for m >= 0.
4. Strong induction on n >= 1 establishes the exact signed identity
   bDet(n + 1) = -S2(n) * digitChanges(n). Taking absolute values gives
   |H_n| = digitChanges(n) for every n >= 0.
-/

private def rueppelFn (k : ℕ) : ℤ :=
  if k + 1 = 2 ^ Nat.log2 (k + 1) then 1 else 0

private def bFn (k : ℕ) : ℤ :=
  if k = 0 then 1 else rueppelFn (k - 1)

private def mhMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => rueppelFn (i.val + j.val)

private def mHMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => rueppelFn (i.val + j.val + 1)

private def mS3Mat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => rueppelFn (i.val + j.val + 2)

private def bMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => bFn (i.val + j.val)

private def hdet (m : ℕ) : ℤ := (mhMat m).det

private def Hdet (m : ℕ) : ℤ := (mHMat m).det

private def S3det (m : ℕ) : ℤ := (mS3Mat m).det

private def bDet (m : ℕ) : ℤ := (bMat m).det

private def digitChangesFn (n : ℕ) : ℕ :=
  if n = 0 then 1
  else ((Finset.range n).filter fun j =>
    (2 : ℕ) ^ (j + 1) ≤ n ∧ (n / 2 ^ j) % 2 ≠ (n / 2 ^ (j + 1)) % 2).card

private lemma rueppelFn_zero : rueppelFn 0 = 1 := by
  decide

private lemma log2_two_mul {a : ℕ} (ha : a ≠ 0) : Nat.log2 (2 * a) = Nat.log2 a + 1 := by
  rw [Nat.log2_eq_iff (by omega)]
  have h1 := Nat.log2_self_le ha
  have h2 := Nat.lt_log2_self (n := a)
  constructor
  · rw [pow_succ]; omega
  · rw [pow_succ, pow_succ]; omega

private lemma rueppelFn_two_mul_add_one (t : ℕ) : rueppelFn (2 * t + 1) = rueppelFn t := by
  unfold rueppelFn
  have h1 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
  rw [h1, log2_two_mul (by omega), pow_succ']
  have hiff : 2 * (t + 1) = 2 * 2 ^ Nat.log2 (t + 1) ↔ t + 1 = 2 ^ Nat.log2 (t + 1) := by omega
  simp [hiff]

private lemma rueppelFn_two_mul_add_two (t : ℕ) : rueppelFn (2 * t + 2) = 0 := by
  unfold rueppelFn
  have hne : 2 * t + 2 + 1 ≠ 2 ^ Nat.log2 (2 * t + 2 + 1) := by
    intro heq
    have hge : 1 ≤ Nat.log2 (2 * t + 2 + 1) := by
      rw [Nat.le_log2 (by omega)]
      omega
    have heven : 2 ∣ 2 ^ Nat.log2 (2 * t + 2 + 1) := dvd_pow_self 2 (by omega)
    rw [← heq] at heven
    omega
  simp [hne]

private lemma bFn_zero : bFn 0 = 1 := by
  rfl

private lemma bFn_succ (k : ℕ) : bFn (k + 1) = rueppelFn k := by
  simp [bFn]

private lemma bFn_two_mul (t : ℕ) : bFn (2 * t) = bFn t := by
  cases t with
  | zero => rfl
  | succ t =>
    have h1 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    rw [h1, bFn_succ, bFn_succ, rueppelFn_two_mul_add_one]

private lemma bFn_two_mul_add_one (t : ℕ) :
    bFn (2 * t + 1) = if t = 0 then 1 else 0 := by
  cases t with
  | zero => simp [bFn_succ, rueppelFn_zero]
  | succ t =>
    have h1 : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [bFn_succ, h1, rueppelFn_two_mul_add_two]
    simp

private def swapPrefix (k : ℕ) : ℕ → Equiv.Perm (Fin k ⊕ Fin k)
  | 0 => 1
  | j + 1 =>
    if h : j < k then
      Equiv.swap (Sum.inl ⟨j, h⟩) (Sum.inr ⟨j, h⟩) * swapPrefix k j
    else
      swapPrefix k j

private lemma swapPrefix_apply_inl (k j : ℕ) (i : Fin k) :
    swapPrefix k j (Sum.inl i) = if i.val < j then Sum.inr i else Sum.inl i := by
  induction j with
  | zero => simp [swapPrefix]
  | succ j ih =>
    unfold swapPrefix
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply, ih]
      by_cases hij : i.val < j
      · have hne1 : Sum.inr i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
        have hne2 : Sum.inr i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
          intro h; cases h; dsimp at *; omega
        have hij1 : i.val < j + 1 := by omega
        simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases heq : i.val = j
        · have hi : i = ⟨j, hjk⟩ := Fin.ext heq
          subst hi
          simp
        · have hne1 : Sum.inl i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
            intro h; cases h; dsimp at *; omega
          have hne2 : Sum.inl i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
          have hij1 : ¬(i.val < j + 1) := by omega
          simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp only [hjk, ↓reduceDIte, ih]
      have h1 : i.val < j ↔ i.val < j + 1 := by omega
      simp [h1]

private lemma swapPrefix_apply_inr (k j : ℕ) (i : Fin k) :
    swapPrefix k j (Sum.inr i) = if i.val < j then Sum.inl i else Sum.inr i := by
  induction j with
  | zero => simp [swapPrefix]
  | succ j ih =>
    unfold swapPrefix
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply, ih]
      by_cases hij : i.val < j
      · have hne1 : Sum.inl i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
          intro h; cases h; dsimp at *; omega
        have hne2 : Sum.inl i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
        have hij1 : i.val < j + 1 := by omega
        simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases heq : i.val = j
        · have hi : i = ⟨j, hjk⟩ := Fin.ext heq
          subst hi
          simp
        · have hne1 : Sum.inr i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
          have hne2 : Sum.inr i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
            intro h; cases h; dsimp at *; omega
          have hij1 : ¬(i.val < j + 1) := by omega
          simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp only [hjk, ↓reduceDIte, ih]
      have h1 : i.val < j ↔ i.val < j + 1 := by omega
      simp [h1]

private lemma swapPrefix_eq_sumComm (k : ℕ) :
    swapPrefix k k = Equiv.sumComm (Fin k) (Fin k) := by
  ext x
  cases x with
  | inl i => simp [swapPrefix_apply_inl, i.isLt]
  | inr i => simp [swapPrefix_apply_inr, i.isLt]

private lemma sign_swapPrefix (k j : ℕ) (hj : j ≤ k) :
    ((Equiv.Perm.sign (swapPrefix k j) : ℤ)) = (-1 : ℤ) ^ j := by
  induction j with
  | zero => simp [swapPrefix]
  | succ j ih =>
    have hjk : j < k := by omega
    simp only [swapPrefix, hjk, ↓reduceDIte, map_mul, Units.val_mul]
    rw [Equiv.Perm.sign_swap (by simp), ih (by omega)]
    simp [pow_succ']

private lemma sign_sumComm_fin (k : ℕ) :
    ((Equiv.Perm.sign (Equiv.sumComm (Fin k) (Fin k)) : ℤ)) = (-1 : ℤ) ^ k := by
  rw [← swapPrefix_eq_sumComm]
  exact sign_swapPrefix k k (le_refl k)

private lemma det_fromBlocks_zero₂₂ {k : ℕ} (E A C : Matrix (Fin k) (Fin k) ℤ) :
    (Matrix.fromBlocks E A C 0).det = (-1 : ℤ) ^ k * A.det * C.det := by
  let σ : Equiv.Perm (Fin k ⊕ Fin k) := Equiv.sumComm (Fin k) (Fin k)
  have hsub : (Matrix.fromBlocks E A C 0).submatrix σ id = Matrix.fromBlocks C 0 E A := by
    ext x y
    cases x <;> cases y <;> rfl
  have hperm := Matrix.det_permute σ (Matrix.fromBlocks E A C 0)
  rw [hsub, Matrix.det_fromBlocks_zero₁₂, sign_sumComm_fin, Int.cast_id] at hperm
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (Matrix.fromBlocks E A C 0).det
        = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (Matrix.fromBlocks E A C 0).det) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℤ) ^ k * (C.det * A.det) := by rw [← hperm]
    _ = (-1 : ℤ) ^ k * A.det * C.det := by ring

private lemma det_fromBlocks_zero₁₁ {k : ℕ} (B C D : Matrix (Fin k) (Fin k) ℤ) :
    (Matrix.fromBlocks 0 B C D).det = (-1 : ℤ) ^ k * B.det * C.det := by
  let σ : Equiv.Perm (Fin k ⊕ Fin k) := Equiv.sumComm (Fin k) (Fin k)
  have hsub : (Matrix.fromBlocks 0 B C D).submatrix σ id = Matrix.fromBlocks C D 0 B := by
    ext x y
    cases x <;> cases y <;> rfl
  have hperm := Matrix.det_permute σ (Matrix.fromBlocks 0 B C D)
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, sign_sumComm_fin, Int.cast_id] at hperm
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (Matrix.fromBlocks 0 B C D).det
        = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (Matrix.fromBlocks 0 B C D).det) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℤ) ^ k * (C.det * B.det) := by rw [← hperm]
    _ = (-1 : ℤ) ^ k * B.det * C.det := by ring

private def evenOddEquiv (m : ℕ) : Fin ((m + 1) / 2) ⊕ Fin (m / 2) ≃ Fin m where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h : x.val % 2 = 0 then
      Sum.inl ⟨x.val / 2, by omega⟩
    else
      Sum.inr ⟨x.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      simp only [show (2 * i.val) % 2 = 0 by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    | inr j =>
      simp only [show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv x := by
    by_cases h : x.val % 2 = 0
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

private lemma Hdet_rec (m : ℕ) : Hdet m = hdet ((m + 1) / 2) * Hdet (m / 2) := by
  unfold Hdet hdet
  have hsub :
      (mHMat m).submatrix (evenOddEquiv m) (evenOddEquiv m) =
        Matrix.fromBlocks (mhMat ((m + 1) / 2)) 0 0 (mHMat (m / 2)) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mHMat, mhMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁]
        have h1 : 2 * i.val + 2 * j.val + 1 = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, mHMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have h1 : 2 * i.val + (2 * j.val + 1) + 1 = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mHMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have h1 : 2 * i.val + 1 + 2 * j.val + 1 = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
      | inr j =>
        simp only [Matrix.submatrix_apply, mHMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) + 1 = 2 * (i.val + j.val + 1) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquiv m) (mHMat m), hsub,
    Matrix.det_fromBlocks_zero₂₁]

private def evenOddEquivEven (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h : x.val % 2 = 0 then
      Sum.inl ⟨x.val / 2, by omega⟩
    else
      Sum.inr ⟨x.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      simp only [show (2 * i.val) % 2 = 0 by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    | inr j =>
      simp only [show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv x := by
    by_cases h : x.val % 2 = 0
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

private lemma hdet_even (k : ℕ) : hdet (2 * k) = (-1 : ℤ) ^ k * hdet k ^ 2 := by
  unfold hdet
  let E : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => rueppelFn (2 * i.val + 2 * j.val)
  have hsub :
      (mhMat (2 * k)).submatrix (evenOddEquivEven k) (evenOddEquivEven k) =
        Matrix.fromBlocks E (mhMat k) (mhMat k) 0 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp [Matrix.submatrix_apply, mhMat, evenOddEquivEven, E]
      | inr j =>
        simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂]
        have h1 : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁]
        have h1 : 2 * i.val + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquivEven k) (mhMat (2 * k)), hsub,
    det_fromBlocks_zero₂₂]
  ring

private def oddSplitEquiv (k : ℕ) : Unit ⊕ (Fin k ⊕ Fin k) ≃ Fin (2 * k + 1) where
  toFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (Sum.inl i) => ⟨2 * (i.val + 1), by omega⟩
    | Sum.inr (Sum.inr j) => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h0 : x.val = 0 then
      Sum.inl ()
    else if h2 : x.val % 2 = 0 then
      Sum.inr (Sum.inl ⟨x.val / 2 - 1, by omega⟩)
    else
      Sum.inr (Sum.inr ⟨x.val / 2, by omega⟩)
  left_inv x := by
    cases x with
    | inl u =>
      cases u
      simp
    | inr y =>
      cases y with
      | inl i =>
        simp only [show ¬(2 * (i.val + 1) = 0) by omega,
          show (2 * (i.val + 1)) % 2 = 0 by omega, ↓reduceDIte]
        congr 2; ext; dsimp; omega
      | inr j =>
        simp only [show ¬(2 * j.val + 1 = 0) by omega,
          show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
        congr 2; ext; dsimp; omega
  right_inv x := by
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceDIte]; ext; dsimp; omega
    · by_cases h2 : x.val % 2 = 0
      · simp only [h0, h2, ↓reduceDIte]; ext; dsimp; omega
      · simp only [h0, h2, ↓reduceDIte]; ext; dsimp; omega

private lemma hdet_odd (k : ℕ) : hdet (2 * k + 1) = (-1 : ℤ) ^ k * Hdet k ^ 2 := by
  unfold hdet Hdet
  let v : Matrix (Fin k ⊕ Fin k) Unit ℤ :=
    Matrix.of fun x _ =>
      match x with
      | Sum.inl _ => 0
      | Sum.inr i => rueppelFn i.val
  let vT : Matrix Unit (Fin k ⊕ Fin k) ℤ :=
    Matrix.of fun _ y =>
      match y with
      | Sum.inl _ => 0
      | Sum.inr j => rueppelFn j.val
  let N : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ :=
    Matrix.fromBlocks 0 (mHMat k) (mHMat k) 0
  have hsub :
      (mhMat (2 * k + 1)).submatrix (oddSplitEquiv k) (oddSplitEquiv k) =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N := by
    ext x y
    cases x with
    | inl u =>
      cases u
      cases y with
      | inl u' =>
        cases u'
        simp [Matrix.submatrix_apply, mhMat, oddSplitEquiv, rueppelFn_zero]
      | inr y' =>
        cases y' with
        | inl j =>
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, vT]
          have h1 : 0 + 2 * (j.val + 1) = 2 * j.val + 2 := by omega
          rw [h1, rueppelFn_two_mul_add_two]
        | inr j =>
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, vT]
          have h1 : 0 + (2 * j.val + 1) = 2 * j.val + 1 := by omega
          rw [h1, rueppelFn_two_mul_add_one]
    | inr x' =>
      cases x' with
      | inl i =>
        cases y with
        | inl u' =>
          cases u'
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, v]
          have h1 : 2 * (i.val + 1) + 0 = 2 * i.val + 2 := by omega
          rw [h1, rueppelFn_two_mul_add_two]
        | inr y' =>
          cases y' with
          | inl j =>
            simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₁₁,
              Matrix.zero_apply]
            have h1 : 2 * (i.val + 1) + 2 * (j.val + 1) = 2 * (i.val + j.val + 1) + 2 := by omega
            rw [h1, rueppelFn_two_mul_add_two]
          | inr j =>
            simp only [Matrix.submatrix_apply, mhMat, mHMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₁₂]
            have h1 : 2 * (i.val + 1) + (2 * j.val + 1) = 2 * (i.val + j.val + 1) + 1 := by omega
            rw [h1, rueppelFn_two_mul_add_one]
      | inr i =>
        cases y with
        | inl u' =>
          cases u'
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, v]
          have h1 : 2 * i.val + 1 + 0 = 2 * i.val + 1 := by omega
          rw [h1, rueppelFn_two_mul_add_one]
        | inr y' =>
          cases y' with
          | inl j =>
            simp only [Matrix.submatrix_apply, mhMat, mHMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₂₁]
            have h1 : 2 * i.val + 1 + 2 * (j.val + 1) = 2 * (i.val + j.val + 1) + 1 := by omega
            rw [h1, rueppelFn_two_mul_add_one]
          | inr j =>
            simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₂₂,
              Matrix.zero_apply]
            have h1 : 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
            rw [h1, rueppelFn_two_mul_add_two]
  let L : Matrix (Unit ⊕ (Fin k ⊕ Fin k)) (Unit ⊕ (Fin k ⊕ Fin k)) ℤ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) 0 (-v) (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ)
  have hLdet : L.det = 1 := by
    simp [L]
  let D : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => -(rueppelFn i.val * rueppelFn j.val)
  have hmul :
      L * Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT 0 (Matrix.fromBlocks 0 (mHMat k) (mHMat k) D) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul,
      add_zero, Matrix.neg_mul, neg_add_cancel]
    congr 1
    ext x y
    cases x <;> cases y <;> simp [Matrix.mul_apply, v, vT, N, D]
  have hdet_eq :
      (Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N).det =
        (L * Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N).det := by
    rw [Matrix.det_mul, hLdet, one_mul]
  rw [← Matrix.det_submatrix_equiv_self (oddSplitEquiv k) (mhMat (2 * k + 1)), hsub, hdet_eq,
    hmul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, det_fromBlocks_zero₁₁]
  ring

private lemma hdet_and_Hdet_sq (m : ℕ) : hdet m = (-1 : ℤ) ^ (m / 2) ∧ Hdet m ^ 2 = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp [hdet, Hdet, mhMat, mHMat]
    · by_cases hmod : m % 2 = 0
      · set k := m / 2
        have hmk : m = 2 * k := by omega
        have hklt : k < m := by omega
        have ⟨hhk, hHk⟩ := ih k hklt
        rw [hmk]
        have hh2k : hdet (2 * k) = (-1 : ℤ) ^ k := by
          rw [hdet_even, hhk]
          have hsq : ((-1 : ℤ) ^ (k / 2)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hsq, mul_one]
        have hH2k : Hdet (2 * k) ^ 2 = 1 := by
          rw [Hdet_rec]
          have h1 : (2 * k + 1) / 2 = k := by omega
          have h2 : (2 * k) / 2 = k := by omega
          rw [h1, h2, mul_pow, hhk, hHk, mul_one]
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        exact ⟨by simpa [show (2 * k) / 2 = k by omega] using hh2k, hH2k⟩
      · set k := m / 2
        have hmk : m = 2 * k + 1 := by omega
        have hklt : k < m := by omega
        have ⟨_, hHk⟩ := ih k hklt
        rw [hmk]
        have hh2k1 : hdet (2 * k + 1) = (-1 : ℤ) ^ k := by
          rw [hdet_odd, hHk, mul_one]
        have hhk1_sq : hdet (k + 1) ^ 2 = 1 := by
          by_cases hk0 : k = 0
          · rw [hk0] at hh2k1 ⊢
            norm_num at hh2k1 ⊢
            rw [hh2k1]
            norm_num
          · have hk1lt : k + 1 < 2 * k + 1 := by omega
            have ⟨hhk1, _⟩ := ih (k + 1) (by omega)
            rw [hhk1, ← pow_mul, mul_comm, pow_mul]; norm_num
        have hH2k1 : Hdet (2 * k + 1) ^ 2 = 1 := by
          rw [Hdet_rec]
          have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          have h2 : (2 * k + 1) / 2 = k := by omega
          rw [h1, h2, mul_pow, hhk1_sq, hHk, mul_one]
        exact ⟨by simpa [show (2 * k + 1) / 2 = k by omega] using hh2k1, hH2k1⟩

private lemma hdet_formula (m : ℕ) : hdet m = (-1 : ℤ) ^ (m / 2) :=
  (hdet_and_Hdet_sq m).1

private lemma Hdet_sq (m : ℕ) : Hdet m ^ 2 = 1 :=
  (hdet_and_Hdet_sq m).2

private lemma S3det_even (k : ℕ) : S3det (2 * k) = (-1 : ℤ) ^ k := by
  unfold S3det
  have hsub :
      (mS3Mat (2 * k)).submatrix (evenOddEquivEven k) (evenOddEquivEven k) =
        Matrix.fromBlocks 0 (mHMat k) (mHMat k) 0 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mS3Mat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
        have h1 : 2 * i.val + 2 * j.val + 2 = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
      | inr j =>
        simp only [Matrix.submatrix_apply, mS3Mat, mHMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂]
        have h1 : 2 * i.val + (2 * j.val + 1) + 2 = 2 * (i.val + j.val + 1) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mS3Mat, mHMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁]
        have h1 : 2 * i.val + 1 + 2 * j.val + 2 = 2 * (i.val + j.val + 1) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, mS3Mat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) + 2 = 2 * (i.val + j.val + 1) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquivEven k) (mS3Mat (2 * k)), hsub,
    det_fromBlocks_zero₁₁]
  have hsq : (mHMat k).det * (mHMat k).det = 1 := by
    simpa [Hdet, sq] using Hdet_sq k
  calc
    (-1 : ℤ) ^ k * (mHMat k).det * (mHMat k).det
        = (-1 : ℤ) ^ k * ((mHMat k).det * (mHMat k).det) := by ring
    _ = (-1 : ℤ) ^ k := by rw [hsq, mul_one]

private lemma S3det_odd (k : ℕ) : S3det (2 * k + 1) = 0 := by
  unfold S3det
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquiv (2 * k + 1)) (mS3Mat (2 * k + 1))]
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hex : ∃ (j : Fin ((2 * k + 1 + 1) / 2)) (i : Fin ((2 * k + 1 + 1) / 2)),
      σ (Sum.inl j) = Sum.inl i := by
    by_contra hno
    push Not at hno
    have hall : ∀ j : Fin ((2 * k + 1 + 1) / 2),
        ∃ r : Fin ((2 * k + 1) / 2), σ (Sum.inl j) = Sum.inr r := by
      intro j
      cases hσ : σ (Sum.inl j) with
      | inl i => exact False.elim (hno j i hσ)
      | inr r => exact ⟨r, rfl⟩
    choose f hf using hall
    have hinj : Function.Injective f := by
      intro j₁ j₂ heq
      have h1 : σ (Sum.inl j₁) = σ (Sum.inl j₂) := by rw [hf j₁, hf j₂, heq]
      exact Sum.inl.inj (σ.injective h1)
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨j, i, hσ⟩ := hex
  have hzero :
      ((mS3Mat (2 * k + 1)).submatrix (evenOddEquiv (2 * k + 1)) (evenOddEquiv (2 * k + 1)))
        (σ (Sum.inl j)) (Sum.inl j) = 0 := by
    rw [hσ]
    simp only [Matrix.submatrix_apply, mS3Mat, Matrix.of_apply, evenOddEquiv, Equiv.coe_fn_mk]
    have h1 : 2 * i.val + 2 * j.val + 2 = 2 * (i.val + j.val) + 2 := by omega
    rw [h1, rueppelFn_two_mul_add_two]
  have hprod :
      (∏ x, ((mS3Mat (2 * k + 1)).submatrix (evenOddEquiv (2 * k + 1)) (evenOddEquiv (2 * k + 1)))
        (σ x) x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (Sum.inl j)) hzero
  rw [hprod, smul_zero]

private def cornerOne (a b : ℕ) : Matrix (Fin (a + 1)) (Fin (b + 1)) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private lemma det_updateRow_zero_single {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) :
    (A.updateRow 0 (Pi.single 0 1)).det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero]
  refine Eq.trans (Finset.sum_eq_single (0 : Fin (k + 1)) ?_ ?_) ?_
  · intro j _ hj
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro h
    exact False.elim (h (Finset.mem_univ 0))
  · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.updateRow_self, Pi.single_eq_same,
      Fin.succAbove_zero]
    have hsub : (A.updateRow 0 (Pi.single 0 1)).submatrix Fin.succ Fin.succ =
        A.submatrix Fin.succ Fin.succ := by
      ext i j
      simp [Matrix.submatrix_apply]
    rw [hsub]

private lemma det_fromBlocks_cornerOne {a b : ℕ}
    (A : Matrix (Fin (a + 1)) (Fin (a + 1)) ℤ)
    (D : Matrix (Fin (b + 1)) (Fin (b + 1)) ℤ) :
    (Matrix.fromBlocks A (cornerOne a b) (cornerOne b a) D).det =
      A.det * D.det -
        (A.submatrix Fin.succ Fin.succ).det * (D.submatrix Fin.succ Fin.succ).det := by
  let X : Matrix (Fin (a + 1) ⊕ Fin (b + 1)) (Fin (a + 1) ⊕ Fin (b + 1)) ℤ :=
    Matrix.fromBlocks A (cornerOne a b) (cornerOne b a) D
  let r₁ : Fin (a + 1) ⊕ Fin (b + 1) → ℤ := Sum.elim (A 0) 0
  let r₂ : Fin (a + 1) ⊕ Fin (b + 1) → ℤ := Pi.single (Sum.inr 0) 1
  have hXeq : X = X.updateRow (Sum.inl 0) (r₁ + r₂) := by
    ext x y
    by_cases hx : x = Sum.inl 0
    · subst hx
      cases y with
      | inl j =>
        simp [X, r₁, r₂, Matrix.updateRow_self, Pi.single_eq_of_ne]
      | inr j =>
        by_cases hj : j = 0
        · subst hj
          simp [X, r₁, r₂, cornerOne, Matrix.updateRow_self]
        · have hne : (Sum.inr j : Fin (a + 1) ⊕ Fin (b + 1)) ≠ Sum.inr 0 := by
            intro h; exact hj (Sum.inr.inj h)
          simp [X, r₁, r₂, cornerOne, hj, hne, Matrix.updateRow_self]
    · simp [Matrix.updateRow_ne hx]
  have hX1 : X.updateRow (Sum.inl 0) r₁ = Matrix.fromBlocks A 0 (cornerOne b a) D := by
    ext x y
    cases x with
    | inl i =>
      by_cases hi : i = 0
      · subst hi
        cases y <;> simp [X, r₁, Matrix.updateRow_self]
      · have hne : (Sum.inl i : Fin (a + 1) ⊕ Fin (b + 1)) ≠ Sum.inl 0 := by
          intro h; exact hi (Sum.inl.inj h)
        cases y <;> simp [X, cornerOne, hi]
    | inr i =>
      have hne : (Sum.inr i : Fin (a + 1) ⊕ Fin (b + 1)) ≠ Sum.inl 0 := by simp
      cases y <;> simp [X]
  let τ : Equiv.Perm (Fin (a + 1) ⊕ Fin (b + 1)) := Equiv.swap (Sum.inl 0) (Sum.inr 0)
  let B' : Matrix (Fin (a + 1)) (Fin (b + 1)) ℤ :=
    Matrix.of fun i j => if i = 0 then D 0 j else 0
  have hX2 :
      (X.updateRow (Sum.inl 0) r₂).submatrix τ id =
        Matrix.fromBlocks (A.updateRow 0 (Pi.single 0 1)) B' 0
          (D.updateRow 0 (Pi.single 0 1)) := by
    ext x y
    cases x with
    | inl i =>
      by_cases hi : i = 0
      · subst hi
        cases y with
        | inl j =>
          by_cases hj : j = 0
          · subst hj
            simp [X, τ, cornerOne, Matrix.submatrix_apply, Matrix.updateRow_ne,
              Matrix.updateRow_self]
          · simp [X, τ, cornerOne, hj, Matrix.submatrix_apply, Matrix.updateRow_ne,
              Matrix.updateRow_self]
        | inr j =>
          simp [X, τ, B', Matrix.submatrix_apply, Matrix.updateRow_ne]
      · have hne1 : (Sum.inl i : Fin (a + 1) ⊕ Fin (b + 1)) ≠ Sum.inl 0 := by
          intro h; exact hi (Sum.inl.inj h)
        have hne2 : (Sum.inl i : Fin (a + 1) ⊕ Fin (b + 1)) ≠ Sum.inr 0 := by simp
        cases y with
        | inl j =>
          simp [Matrix.submatrix_apply, τ, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
            Matrix.updateRow_ne hne1, X, Matrix.updateRow_ne hi]
        | inr j =>
          simp [X, τ, B', cornerOne, hi, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
            Matrix.submatrix_apply]
    | inr i =>
      by_cases hi : i = 0
      · subst hi
        cases y with
        | inl j =>
          simp [X, τ, r₂, Matrix.submatrix_apply, Matrix.updateRow_self, Pi.single_eq_of_ne]
        | inr j =>
          by_cases hj : j = 0
          · subst hj
            simp [X, τ, r₂, Matrix.submatrix_apply, Matrix.updateRow_self]
          · have hne : (Sum.inr j : Fin (a + 1) ⊕ Fin (b + 1)) ≠ Sum.inr 0 := by
              intro h; exact hj (Sum.inr.inj h)
            simp [X, τ, r₂, hj, Matrix.submatrix_apply, Matrix.updateRow_self]
      · have hne1 : (Sum.inr i : Fin (a + 1) ⊕ Fin (b + 1)) ≠ Sum.inl 0 := by simp
        have hne2 : (Sum.inr i : Fin (a + 1) ⊕ Fin (b + 1)) ≠ Sum.inr 0 := by
          intro h; exact hi (Sum.inr.inj h)
        cases y with
        | inl j =>
          simp [X, τ, cornerOne, hi, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
            Matrix.submatrix_apply]
        | inr j =>
          simp [X, τ, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Matrix.submatrix_apply,
            Matrix.updateRow_ne hi]
  have hdetX2 :
      (X.updateRow (Sum.inl 0) r₂).det =
        -((A.submatrix Fin.succ Fin.succ).det * (D.submatrix Fin.succ Fin.succ).det) := by
    have hperm := Matrix.det_permute τ (X.updateRow (Sum.inl 0) r₂)
    have hsign : ((Equiv.Perm.sign τ : ℤ)) = -1 := by
      simp [τ]
    rw [hX2, Matrix.det_fromBlocks_zero₂₁, det_updateRow_zero_single, det_updateRow_zero_single,
      hsign, Int.cast_id] at hperm
    linarith
  have hdetX1 : (X.updateRow (Sum.inl 0) r₁).det = A.det * D.det := by
    rw [hX1, Matrix.det_fromBlocks_zero₁₂]
  have hadd : X.det = (X.updateRow (Sum.inl 0) r₁).det + (X.updateRow (Sum.inl 0) r₂).det := by
    conv_lhs => rw [hXeq]
    exact Matrix.det_updateRow_add X (Sum.inl 0) r₁ r₂
  rw [hadd, hdetX1, hdetX2]
  ring

private def evenOddEquivOddLen (m : ℕ) : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h : x.val % 2 = 0 then
      Sum.inl ⟨x.val / 2, by omega⟩
    else
      Sum.inr ⟨x.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      simp only [show (2 * i.val) % 2 = 0 by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    | inr j =>
      simp only [show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv x := by
    by_cases h : x.val % 2 = 0
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

private lemma bMat_submatrix_succ (k : ℕ) :
    (bMat (k + 1)).submatrix Fin.succ Fin.succ = mHMat k := by
  ext i j
  simp only [Matrix.submatrix_apply, bMat, mHMat, Matrix.of_apply, Fin.val_succ]
  have h1 : i.val + 1 + (j.val + 1) = (i.val + j.val + 1) + 1 := by omega
  rw [h1, bFn_succ]

private lemma mhMat_submatrix_succ (k : ℕ) :
    (mhMat (k + 1)).submatrix Fin.succ Fin.succ = mS3Mat k := by
  ext i j
  simp only [Matrix.submatrix_apply, mhMat, mS3Mat, Matrix.of_apply, Fin.val_succ]
  have h1 : i.val + 1 + (j.val + 1) = i.val + j.val + 2 := by omega
  rw [h1]

private lemma bDet_odd_len (k : ℕ) :
    bDet (2 * (k + 1) + 1) = bDet (k + 2) * hdet (k + 1) - Hdet (k + 1) * S3det k := by
  unfold bDet hdet Hdet S3det
  have hsub :
      (bMat (2 * (k + 1) + 1)).submatrix (evenOddEquivOddLen (k + 1)) (evenOddEquivOddLen (k + 1)) =
        Matrix.fromBlocks (bMat (k + 2)) (cornerOne (k + 1) k) (cornerOne k (k + 1)) (mhMat (k + 1)) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, bMat, Matrix.of_apply, evenOddEquivOddLen,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁]
        have h1 : 2 * i.val + 2 * j.val = 2 * (i.val + j.val) := by omega
        rw [h1, bFn_two_mul]
      | inr j =>
        simp only [Matrix.submatrix_apply, bMat, cornerOne, Matrix.of_apply, evenOddEquivOddLen,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂]
        have h1 : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, bFn_two_mul_add_one]
        simp
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, bMat, cornerOne, Matrix.of_apply, evenOddEquivOddLen,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁]
        have h1 : 2 * i.val + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, bFn_two_mul_add_one]
        simp
      | inr j =>
        simp only [Matrix.submatrix_apply, bMat, mhMat, Matrix.of_apply, evenOddEquivOddLen,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val + 1) := by omega
        rw [h1, bFn_two_mul, bFn_succ]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquivOddLen (k + 1)) (bMat (2 * (k + 1) + 1)),
    hsub, det_fromBlocks_cornerOne, bMat_submatrix_succ, mhMat_submatrix_succ]

private lemma bDet_even_len (m : ℕ) :
    bDet (2 * (m + 1)) = bDet (m + 1) * hdet (m + 1) - Hdet m * S3det m := by
  unfold bDet hdet Hdet S3det
  have hsub :
      (bMat (2 * (m + 1))).submatrix (evenOddEquivEven (m + 1)) (evenOddEquivEven (m + 1)) =
        Matrix.fromBlocks (bMat (m + 1)) (cornerOne m m) (cornerOne m m) (mhMat (m + 1)) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, bMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁]
        have h1 : 2 * i.val + 2 * j.val = 2 * (i.val + j.val) := by omega
        rw [h1, bFn_two_mul]
      | inr j =>
        simp only [Matrix.submatrix_apply, bMat, cornerOne, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂]
        have h1 : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, bFn_two_mul_add_one]
        simp
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, bMat, cornerOne, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁]
        have h1 : 2 * i.val + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, bFn_two_mul_add_one]
        simp
      | inr j =>
        simp only [Matrix.submatrix_apply, bMat, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val + 1) := by omega
        rw [h1, bFn_two_mul, bFn_succ]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquivEven (m + 1)) (bMat (2 * (m + 1))),
    hsub, det_fromBlocks_cornerOne, bMat_submatrix_succ, mhMat_submatrix_succ]

private lemma digitChangesFn_zero : digitChangesFn 0 = 1 := by
  rfl

private lemma digitChangesFn_one : digitChangesFn 1 = 0 := by
  decide

private lemma digitChangesFn_eq_card_ge {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    digitChangesFn n =
      ((Finset.range N).filter fun j =>
        (2 : ℕ) ^ (j + 1) ≤ n ∧ (n / 2 ^ j) % 2 ≠ (n / 2 ^ (j + 1)) % 2).card := by
  unfold digitChangesFn
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, h1, h2⟩
    exact ⟨by omega, h1, h2⟩
  · rintro ⟨_, h1, h2⟩
    have hlt : j < 2 ^ (j + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by omega))
    exact ⟨by omega, h1, h2⟩

private lemma digitChangesFn_step {m b : ℕ} (hm : 1 ≤ m) (hb : b < 2) :
    digitChangesFn (2 * m + b) =
      digitChangesFn m + if b ≠ m % 2 then 1 else 0 := by
  have hn : 1 ≤ 2 * m + b := by omega
  have hcard1 := digitChangesFn_eq_card_ge hn (show 2 * m + b ≤ 2 * m + b + 1 by omega)
  have hcard2 := digitChangesFn_eq_card_ge hm (show m ≤ 2 * m + b by omega)
  rw [hcard1, hcard2]
  let P : ℕ → Prop := fun j =>
    (2 : ℕ) ^ (j + 1) ≤ 2 * m + b ∧
      ((2 * m + b) / 2 ^ j) % 2 ≠ ((2 * m + b) / 2 ^ (j + 1)) % 2
  let Q : ℕ → Prop := fun j =>
    (2 : ℕ) ^ (j + 1) ≤ m ∧ (m / 2 ^ j) % 2 ≠ (m / 2 ^ (j + 1)) % 2
  have hP0 : P 0 ↔ b ≠ m % 2 := by
    dsimp only [P]
    have hle : (2 : ℕ) ^ (0 + 1) ≤ 2 * m + b := by omega
    have hd0 : (2 * m + b) / 2 ^ 0 % 2 = b := by simp; omega
    have hd1 : (2 * m + b) / 2 ^ (0 + 1) = m := by simp; omega
    rw [hd0, hd1]
    exact ⟨fun h => h.2, fun h => ⟨hle, h⟩⟩
  have hPsucc : ∀ j, P (j + 1) ↔ Q j := by
    intro j
    dsimp only [P, Q]
    have hd1 : (2 * m + b) / 2 ^ (j + 1) = m / 2 ^ j := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (2 * m + b) / 2 = m := by omega
      rw [hdiv]
    have hd2 : (2 * m + b) / 2 ^ (j + 1 + 1) = m / 2 ^ (j + 1) := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (2 * m + b) / 2 = m := by omega
      rw [hdiv]
    have hle : (2 : ℕ) ^ (j + 1 + 1) ≤ 2 * m + b ↔ (2 : ℕ) ^ (j + 1) ≤ m := by
      rw [pow_succ']
      omega
    rw [hle, hd1, hd2]
  have hsplit :
      ((Finset.range (2 * m + b + 1)).filter P).card =
        ((Finset.range (2 * m + b)).filter (fun j => P (j + 1))).card +
          if P 0 then 1 else 0 := by
    have hsum : ∀ (K : ℕ) (R : ℕ → Prop) [DecidablePred R],
        ((Finset.range K).filter R).card = Finset.sum (Finset.range K) (fun j => if R j then 1 else 0) := by
      intro K R _
      exact Finset.card_filter R (Finset.range K)
    rw [hsum, hsum, Finset.sum_range_succ']
  rw [hsplit]
  have hfil : ((Finset.range (2 * m + b)).filter (fun j => P (j + 1))) =
      (Finset.range (2 * m + b)).filter Q := by
    ext j
    simp [hPsucc]
  rw [hfil]
  simp only [hP0]
  rfl

private lemma bDet_eq_neg_Hdet_mul_digitChanges (n : ℕ) (hn : 1 ≤ n) :
    bDet (n + 1) = -Hdet n * (digitChangesFn n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have hb2 : bDet 2 = 0 := by
        unfold bDet bMat
        rw [Matrix.det_fin_two]
        decide
      rw [hb2, digitChangesFn_one]
      simp
    · by_cases hmod2 : n % 2 = 0
      · set m := n / 2
        have hm1 : 1 ≤ m := by omega
        have hnm : n = 2 * m := by omega
        rw [hnm]
        have hrec : bDet (2 * m + 1) = bDet (m + 1) * hdet m - Hdet m * S3det (m - 1) := by
          have h1 : m - 1 + 1 = m := by omega
          have h2 : m - 1 + 2 = m + 1 := by omega
          simpa [h1, h2] using bDet_odd_len (m - 1)
        have hHm : Hdet (2 * m) = hdet m * Hdet m := by
          rw [Hdet_rec]
          have h1 : (2 * m + 1) / 2 = m := by omega
          have h2 : (2 * m) / 2 = m := by omega
          rw [h1, h2]
        have hih : bDet (m + 1) = -Hdet m * (digitChangesFn m : ℤ) := ih m (by omega) hm1
        have hdc : digitChangesFn (2 * m) = digitChangesFn m + if 0 ≠ m % 2 then 1 else 0 := by
          simpa using digitChangesFn_step (b := 0) hm1 (by omega)
        by_cases hmmod : m % 2 = 0
        · set r := m / 2
          have hmr : m = 2 * r := by omega
          have hr1 : 1 ≤ r := by omega
          have hm1odd : m - 1 = 2 * (r - 1) + 1 := by omega
          rw [hrec, hm1odd, S3det_odd, mul_zero, sub_zero, hih, hHm, hdc]
          simp only [hmmod, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
          ring
        · set r := m / 2
          have hmr : m = 2 * r + 1 := by omega
          have hm1even : m - 1 = 2 * r := by omega
          have hhm : hdet m = (-1 : ℤ) ^ r := by
            rw [hdet_formula, hmr]
            have hdiv : (2 * r + 1) / 2 = r := by omega
            rw [hdiv]
          rw [hrec, hm1even, S3det_even, hih, hHm, hhm, hdc]
          have hne : (0 : ℕ) ≠ m % 2 := by omega
          simp [hne]
          ring
      · set m := n / 2
        have hm1 : 1 ≤ m := by omega
        have hnm : n = 2 * m + 1 := by omega
        rw [hnm]
        have hrec : bDet (2 * m + 1 + 1) = bDet (m + 1) * hdet (m + 1) - Hdet m * S3det m := by
          have hlen : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
          rw [hlen]
          exact bDet_even_len m
        have hHm : Hdet (2 * m + 1) = hdet (m + 1) * Hdet m := by
          rw [Hdet_rec]
          have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
          have h2 : (2 * m + 1) / 2 = m := by omega
          rw [h1, h2]
        have hih : bDet (m + 1) = -Hdet m * (digitChangesFn m : ℤ) := ih m (by omega) hm1
        have hdc : digitChangesFn (2 * m + 1) = digitChangesFn m + if 1 ≠ m % 2 then 1 else 0 := by
          exact digitChangesFn_step (b := 1) hm1 (by omega)
        by_cases hmmod : m % 2 = 0
        · set r := m / 2
          have hmr : m = 2 * r := by omega
          have hhm1 : hdet (m + 1) = (-1 : ℤ) ^ r := by
            rw [hdet_formula, hmr]
            have hdiv : (2 * r + 1) / 2 = r := by omega
            rw [hdiv]
          rw [hrec, hmr, S3det_even, ← hmr, hih, hHm, hhm1, hdc]
          have hne : (1 : ℕ) ≠ m % 2 := by omega
          simp [hne]
          ring
        · set r := m / 2
          have hmr : m = 2 * r + 1 := by omega
          rw [hrec, hmr, S3det_odd, ← hmr, mul_zero, sub_zero, hih, hHm, hdc]
          have hne : ¬((1 : ℕ) ≠ m % 2) := by omega
          simp only [hne, ↓reduceIte, add_zero]
          ring

private lemma coeff_signed_eq_bFn (index : ℕ) :
    (-1 : ℤ) ^ index *
      (if index = 0 then (1 : ℤ)
       else if index = 1 then -1
       else if index ∈ (Finset.range index).image (fun k => (2 : ℕ) ^ (k + 1)) then 1
       else 0) = bFn index := by
  by_cases h0 : index = 0
  · subst h0; simp [bFn]
  · by_cases h1 : index = 1
    · subst h1; simp [bFn, rueppelFn_zero]
    · simp only [h0, h1, ↓reduceIte]
      have hge2 : 2 ≤ index := by omega
      have hiff :
          index ∈ (Finset.range index).image (fun k => (2 : ℕ) ^ (k + 1)) ↔
            index = 2 ^ Nat.log2 index := by
        constructor
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
          rw [← hk, Nat.log2_two_pow]
        · intro heq
          have hlog : 1 ≤ Nat.log2 index := by
            rw [Nat.le_log2 (by omega)]
            omega
          refine Finset.mem_image.mpr ⟨Nat.log2 index - 1, Finset.mem_range.mpr ?_, ?_⟩
          · have hlt : Nat.log2 index - 1 < 2 ^ (Nat.log2 index - 1) := Nat.lt_two_pow_self
            have hle : 2 ^ (Nat.log2 index - 1) ≤ 2 ^ Nat.log2 index :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          · have hsucc : Nat.log2 index - 1 + 1 = Nat.log2 index := by omega
            rw [hsucc, ← heq]
      have hb : bFn index = if index = 2 ^ Nat.log2 index then 1 else 0 := by
        unfold bFn rueppelFn
        simp only [h0, ↓reduceIte]
        have hsub : index - 1 + 1 = index := by omega
        rw [hsub]
      simp only [hiff, hb]
      by_cases hpow : index = 2 ^ Nat.log2 index
      · have hlog : 1 ≤ Nat.log2 index := by
          rw [Nat.le_log2 (by omega)]
          omega
        have heven : Even index := by
          rw [hpow]
          have hsucc : Nat.log2 index = (Nat.log2 index - 1) + 1 := by omega
          rw [hsucc, pow_succ']
          exact even_two_mul _
        rw [Even.neg_one_pow heven, one_mul]
      · simp only [hpow, ↓reduceIte, mul_zero]

private lemma target_det_eq_bDet (n : ℕ) :
    (Matrix.of fun i j : Fin (n + 1) =>
      if i.val + j.val = 0 then (1 : ℤ)
      else if i.val + j.val = 1 then -1
      else if i.val + j.val ∈ (Finset.range (i.val + j.val)).image (fun k => (2 : ℕ) ^ (k + 1)) then 1
      else 0).det = bDet (n + 1) := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j =>
      if i.val + j.val = 0 then (1 : ℤ)
      else if i.val + j.val = 1 then -1
      else if i.val + j.val ∈ (Finset.range (i.val + j.val)).image (fun k => (2 : ℕ) ^ (k + 1)) then 1
      else 0
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.diagonal fun i : Fin (n + 1) => (-1 : ℤ) ^ i.val
  have hDMD : D * M * D = bMat (n + 1) := by
    ext i j
    simp only [D, M, bMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    calc
      (-1 : ℤ) ^ i.val *
          (if i.val + j.val = 0 then (1 : ℤ)
           else if i.val + j.val = 1 then -1
           else if i.val + j.val ∈ (Finset.range (i.val + j.val)).image (fun k => (2 : ℕ) ^ (k + 1)) then 1
           else 0) * (-1 : ℤ) ^ j.val
          = ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ j.val) *
              (if i.val + j.val = 0 then (1 : ℤ)
               else if i.val + j.val = 1 then -1
               else if i.val + j.val ∈ (Finset.range (i.val + j.val)).image (fun k => (2 : ℕ) ^ (k + 1)) then 1
               else 0) := by ring
      _ = (-1 : ℤ) ^ (i.val + j.val) *
            (if i.val + j.val = 0 then (1 : ℤ)
             else if i.val + j.val = 1 then -1
             else if i.val + j.val ∈ (Finset.range (i.val + j.val)).image (fun k => (2 : ℕ) ^ (k + 1)) then 1
             else 0) := by rw [← pow_add]
      _ = bFn (i.val + j.val) := coeff_signed_eq_bFn (i.val + j.val)
  have hDsq : D.det * D.det = 1 := by
    simp only [D, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hdet : (D * M * D).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    calc
      D.det * M.det * D.det = (D.det * D.det) * M.det := by ring
      _ = M.det := by rw [hDsq, one_mul]
  unfold bDet
  rw [← hDMD, hdet]

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  change Int.natAbs
    ((Matrix.of fun i j : Fin (n + 1) =>
      if i.val + j.val = 0 then (1 : ℤ)
      else if i.val + j.val = 1 then -1
      else if i.val + j.val ∈ (Finset.range (i.val + j.val)).image (fun k => (2 : ℕ) ^ (k + 1)) then 1
      else 0).det) = digitChangesFn n
  rw [target_det_eq_bDet]
  by_cases hn0 : n = 0
  · subst hn0
    have hb1 : bDet 1 = 1 := by
      unfold bDet bMat
      rw [Matrix.det_fin_one]
      rfl
    rw [hb1, digitChangesFn_zero]
    rfl
  · rw [bDet_eq_neg_Hdet_mul_digitChanges n (by omega), Int.natAbs_mul, Int.natAbs_neg,
      Int.natAbs_natCast]
    have hHabs : Int.natAbs (Hdet n) = 1 := by
      rcases sq_eq_one_iff.mp (Hdet_sq n) with h | h <;> simp [h]
    rw [hHabs, one_mul]
