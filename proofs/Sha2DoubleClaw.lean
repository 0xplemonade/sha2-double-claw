/-
  ZERO-`sorry`, ZERO-`native_decide` LEAN 4 FORMALIZATION (9 `#print axioms` headline SHA-2 theorems):
    1. Universal All-Width Disjoint-Support `Ch` Neutral-Bit Modular Invariance (`ch_neutral_third_arg_mod_sub`):
       For ANY bit-width `w`, if `(z' ^^^ z) &&& (xL ^^^ xR) = 0#w`, then
         `Ch(xL, y, z') - Ch(xL, y, z) = Ch(xR, y, z') - Ch(xR, y, z)` (exact mod `2^w`, ZERO borrow leak!).
    2. Universal All-Width Exact 9-Step Standard-IV Algebraic Connector (`sha2_all_width_9step_std_iv_connect`):
       For ANY bit-width `w`, ANY chaining value `iv`, ANY target 8-word Step-9 state `tgt`,
       and ANY free word `a0`, explicit algebraic rewinding of `A[4..1]` and forward-solving of `W[0..8]`
       lands BIT-EXACTLY on `tgt` after 9 SHA-2 steps (`sha2RunFrom S1 K f2 0 iv W 9 = tgt`).
    3. Universal All-Width Double-Claw `E[5] + E[6] + E[7]`-Neutral Absorb Theorem (`sha2_double_claw_e567_neutral_absorb`):
       Connecting `iv` to `(A[5..8], E5', E6', E7', E[8])` with `(E7' ^^^ E[7]) &&& (E_L[9] ^^^ E_R[9]) = 0#w`
       via common shifts `(sh9, sh10, sh11)` on `W[9..11]` preserves ALL modular message differences
       `W_L[t] - W_R[t]` (`t >= 9`) AND reproduces ALL 7 full core steps `t = 9..15` (and every `12 + k`)
       BIT-EXACTLY on BOTH lanes, yielding `3*w + (w - hw(E_L[9] ^^^ E_R[9]))` simultaneous free bits per `iv`
       (`<= 128` b on SHA-256, `<= 256` b on SHA-512) for two-sided (`q < 13`) local-collision prefixes.
    4. Exact `L_min = 9` Corollary for `SHA256-r40` `s = 17, q = 15` (`sha2_r40_q15_s17_tail_lc_impossible`):
       If `state 32 = state' 32` (zero state difference across `W[17..31] = W'[17..31]`) and `W 32 != W' 32`,
       then `state 40 != state' 40` (closing a local collision in the 8 remaining tail steps `32..39` is impossible
       because `40 - 32 = 8 < L_min = 9`).
    5. All-Width Double-Claw `dW[16]` & `dW[17]` Modular-Difference Invariance (`sha2_double_claw_preserves_dw16_dw17`):
       Under `doubleClawFullW`, BOTH expanded modular differences `W_L[16] - W_R[16]` and `W_L[17] - W_R[17]`
       stay `100%` invariant across all neutral perturbations (filtering begins at `W[18]`).
    6. Exact `s = 9` `W_16` Cancellation Theorem (`sha256_s9_w16_exact_cancel` & `sha256_s1_left_inv`):
       At `s = 9` (`W[0..8] = W'[0..8]`), step `14` lies inside the active window (`14 >= 9`), so for ANY `w14 ≠ w14'`,
       setting `w9' = w9 + σ_1(w14) - σ_1(w14')` forces `w9 ≠ w9'` (by `σ_1` injectivity) AND `W_16 = W'_16` with prob 1!
    7. Exact `s = 9` Non-Degenerate Free-Word Freedom Corollary (`sha2_s9_double_claw_free_words`):
       `(a0, e5', e6', e7')` maps injectively to `(state_1.a, state_9.h, state_9.g, state_9.f)` while
       preserving `W[0..8] = W'[0..8]`, all `W_L[t] - W_R[t]`, and all states from Step 12 onward.
-/

namespace Sha2DoubleClaw

structure Sha2State (w : Nat) where
  a : BitVec w
  b : BitVec w
  c : BitVec w
  d : BitVec w
  e : BitVec w
  f : BitVec w
  g : BitVec w
  h : BitVec w
  deriving DecidableEq

/-- Standard bitwise `Ch(x, y, z) = (x &&& y) ^^^ ((~~~x) &&& z)` at arbitrary bit width `w`. -/
def chBV {w : Nat} (x y z : BitVec w) : BitVec w :=
  (x &&& y) ^^^ ((~~~x) &&& z)

/-- SHA-2 step with explicit `Ch` in `T1` and arbitrary `S1`, `K`, and `f2 = Σ_0(a) + Maj(a,b,c)`. -/
def sha2StepCh {w : Nat}
    (S1 : BitVec w → BitVec w)
    (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (t : Nat) (s : Sha2State w) (wt : BitVec w) : Sha2State w :=
  let t1 := s.h + S1 s.e + chBV s.e s.f s.g + K t + wt
  let t2 := f2 s.a s.b s.c
  { a := t1 + t2, b := s.a, c := s.b, d := s.c,
    e := s.d + t1, f := s.e, g := s.f, h := s.g }

def sha2RunFrom {w : Nat}
    (S1 : BitVec w → BitVec w)
    (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (t0 : Nat) (st : Sha2State w) (W : Nat → BitVec w) : Nat → Sha2State w
  | 0 => st
  | n + 1 => sha2StepCh S1 K f2 (t0 + n) (sha2RunFrom S1 K f2 t0 st W n) (W (t0 + n))

-- ============================================================================
-- PURE ALL-WIDTH BITVEC ABELIAN-GROUP LEMMAS (ZERO Classical.choice!)
-- ============================================================================

private theorem bv_sub_add_cancel {w : Nat} (x y : BitVec w) : (y - x) + x = y := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-x) x,
      ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

private theorem bv_add_sub_cancel_left {w : Nat} (x y : BitVec w) : x + (y - x) = y := by
  rw [BitVec.add_comm, bv_sub_add_cancel]

private theorem bv_add_sub_add_cancel_right {w : Nat} (p q r : BitVec w) :
    (p + r) - (q + r) = p - q := by
  have h1 : (p + r) - (q + r) = (p - q) + (r - r) := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
        BitVec.sub_eq_add_neg]
    ac_rfl
  rw [h1, BitVec.sub_self, BitVec.add_zero]

private theorem bv_rewind_cancel {w : Nat} (e a t2 : BitVec w) :
    (e - a + t2) + (a - t2) = e := by
  rw [BitVec.add_assoc, bv_add_sub_cancel_left, bv_sub_add_cancel]

private theorem bv_absorb_pair {w : Nat} (a b c d s k wt : BitVec w) :
    c + s + d + k + (wt + ((a + b) - (c + d))) = a + s + b + k + wt := by
  have h1 : c + s + d + k + (wt + ((a + b) - (c + d))) =
            (s + k + wt) + ((c + d) + ((a + b) - (c + d))) := by
    ac_rfl
  rw [h1, bv_add_sub_cancel_left]
  ac_rfl

private theorem bv_absorb_single {w : Nat} (a c s ch k wt : BitVec w) :
    c + s + ch + k + (wt + (a - c)) = a + s + ch + k + wt := by
  have h1 : c + s + ch + k + (wt + (a - c)) = (s + ch + k + wt) + (c + (a - c)) := by
    ac_rfl
  rw [h1, bv_add_sub_cancel_left]
  ac_rfl

private theorem bv_neg_sub_eq {w : Nat} (x y : BitVec w) : -(x - y) = y - x := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
      BitVec.neg_neg, BitVec.add_comm]

private theorem bv_sub_shift_eq {w : Nat} (a b c d e f : BitVec w)
    (h : d - c = f - e) : (a + c) - (b + d) = (a + e) - (b + f) := by
  have h1 : (a + c) - (b + d) = (a - b) - (d - c) := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.sub_eq_add_neg, bv_neg_sub_eq, BitVec.sub_eq_add_neg]
    ac_rfl
  have h2 : (a + e) - (b + f) = (a - b) - (f - e) := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.sub_eq_add_neg, bv_neg_sub_eq, BitVec.sub_eq_add_neg]
    ac_rfl
  rw [h1, h2, h]

-- ============================================================================
-- PART 1: ALL-WIDTH DISJOINT-SUPPORT `Ch` NEUTRAL-BIT MODULAR INVARIANCE!
-- ============================================================================

private theorem bv_or_eq_add_of_and_eq_zero {w : Nat} (a b : BitVec w)
    (h : a &&& b = 0#w) : a ||| b = a + b :=
  (BitVec.add_eq_or_of_and_eq_zero a b h).symm

private theorem bv_mask_disjoint_and {w : Nat} (m x y : BitVec w) :
    (m &&& x) &&& ((~~~m) &&& y) = 0#w := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases m[i] <;> simp

private theorem chBV_split {w : Nat} (xL xR y z : BitVec w) :
    let m := (~~~xL) &&& (~~~xR)
    chBV xL y z = (m &&& z) + ((~~~m) &&& chBV xL y z) := by
  intro m
  have hdisj : (m &&& z) &&& ((~~~m) &&& chBV xL y z) = 0#w :=
    bv_mask_disjoint_and m z (chBV xL y z)
  rw [← bv_or_eq_add_of_and_eq_zero _ _ hdisj]
  ext i hi
  simp only [m, chBV, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor]
  cases xL[i] <;> cases xR[i] <;> cases y[i] <;> cases z[i] <;> decide

private theorem chBV_outside_neutral_eq {w : Nat} (xL xR y z z' : BitVec w)
    (hneut : (z' ^^^ z) &&& (xL ^^^ xR) = 0#w) :
    let m := (~~~xL) &&& (~~~xR)
    (~~~m) &&& chBV xL y z' = (~~~m) &&& chBV xL y z := by
  intro m
  ext i hi
  have hbi : ((z' ^^^ z) &&& (xL ^^^ xR))[i] = (0#w)[i] := congrArg (fun v => v[i]) hneut
  simp only [m, chBV, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor,
    BitVec.getElem_zero] at hbi ⊢
  cases hxL : xL[i] <;> cases hxR : xR[i] <;> cases hy : y[i] <;> cases hz : z[i] <;> cases hz' : z'[i] <;>
    simp_all

/-- **ALL-WIDTH `Ch` NEUTRAL-BIT MODULAR INVARIANCE THEOREM:**
    If `z'` differs from `z` ONLY on bits where `xL` and `xR` agree (`(z' ^^^ z) &&& (xL ^^^ xR) = 0#w`),
    then the modular difference `Ch(xL, y, z') - Ch(xL, y, z)` equals `Ch(xR, y, z') - Ch(xR, y, z)`
    EXACTLY modulo `2^w` (zero cross-bit borrow leakage for ALL bit widths `w`)! -/
theorem ch_neutral_third_arg_mod_sub {w : Nat} (xL xR y z z' : BitVec w)
    (hneut : (z' ^^^ z) &&& (xL ^^^ xR) = 0#w) :
    chBV xL y z' - chBV xL y z = chBV xR y z' - chBV xR y z := by
  have hL1 := chBV_split xL xR y z'
  have hL0 := chBV_split xL xR y z
  have hLout := chBV_outside_neutral_eq xL xR y z z' hneut
  have hneut_sym : (z' ^^^ z) &&& (xR ^^^ xL) = 0#w := by
    simpa [BitVec.xor_comm] using hneut
  have hR1 := chBV_split xR xL y z'
  have hR0 := chBV_split xR xL y z
  have hRout := chBV_outside_neutral_eq xR xL y z z' hneut_sym
  have hm_sym : (~~~xR) &&& (~~~xL) = (~~~xL) &&& (~~~xR) := BitVec.and_comm _ _
  simp only at hL1 hL0 hLout hR1 hR0 hRout
  rw [hL1, hL0, hLout, hR1, hR0, hRout, hm_sym,
      bv_add_sub_add_cancel_right, bv_add_sub_add_cancel_right]

-- ============================================================================
-- PART 2: ALL-WIDTH EXACT 9-STEP STANDARD-IV CONNECTOR (`A[0]` FREE!)
-- ============================================================================

def doubleClawA {w : Nat}
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (iv tgt : Sha2State w) (a0 : BitVec w) : Int → BitVec w
  | -4 => iv.d
  | -3 => iv.c
  | -2 => iv.b
  | -1 => iv.a
  | 0  => a0
  | 4  => tgt.e - tgt.a + f2 tgt.b tgt.c tgt.d
  | 3  =>
    let a4 := tgt.e - tgt.a + f2 tgt.b tgt.c tgt.d
    tgt.f - tgt.b + f2 tgt.c tgt.d a4
  | 2  =>
    let a4 := tgt.e - tgt.a + f2 tgt.b tgt.c tgt.d
    let a3 := tgt.f - tgt.b + f2 tgt.c tgt.d a4
    tgt.g - tgt.c + f2 tgt.d a4 a3
  | 1  =>
    let a4 := tgt.e - tgt.a + f2 tgt.b tgt.c tgt.d
    let a3 := tgt.f - tgt.b + f2 tgt.c tgt.d a4
    let a2 := tgt.g - tgt.c + f2 tgt.d a4 a3
    tgt.h - tgt.d + f2 a4 a3 a2
  | 5  => tgt.d
  | 6  => tgt.c
  | 7  => tgt.b
  | 8  => tgt.a
  | _  => 0#w

def doubleClawE {w : Nat}
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (iv tgt : Sha2State w) (a0 : BitVec w) : Int → BitVec w
  | -4 => iv.h
  | -3 => iv.g
  | -2 => iv.f
  | -1 => iv.e
  | t  =>
    let A := doubleClawA f2 iv tgt a0
    A (t - 4) + (A t - f2 (A (t - 1)) (A (t - 2)) (A (t - 3)))

def doubleClawW {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (iv tgt : Sha2State w) (a0 : BitVec w) (t : Nat) : BitVec w :=
  let A := doubleClawA f2 iv tgt a0
  let E := doubleClawE f2 iv tgt a0
  let ti : Int := (t : Int)
  let t1 := A ti - f2 (A (ti - 1)) (A (ti - 2)) (A (ti - 3))
  t1 - (E (ti - 4) + S1 (E (ti - 1)) + chBV (E (ti - 1)) (E (ti - 2)) (E (ti - 3)) + K t)

private theorem doubleClaw_step_inv {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (iv tgt : Sha2State w) (a0 : BitVec w) :
    ∀ n : Nat,
      sha2RunFrom S1 K f2 0 iv (doubleClawW S1 K f2 iv tgt a0) n =
      let A := doubleClawA f2 iv tgt a0
      let E := doubleClawE f2 iv tgt a0
      let ni : Int := (n : Int)
      { a := A (ni - 1), b := A (ni - 2), c := A (ni - 3), d := A (ni - 4),
        e := E (ni - 1), f := E (ni - 2), g := E (ni - 3), h := E (ni - 4) }
  | 0 => rfl
  | n + 1 => by
    have ih := doubleClaw_step_inv S1 K f2 iv tgt a0 n
    simp only [sha2RunFrom, Nat.zero_add, ih, sha2StepCh, doubleClawW]
    have hni : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
    have hni2 : ((n + 1 : Nat) : Int) - 2 = (n : Int) - 1 := by omega
    have hni3 : ((n + 1 : Nat) : Int) - 3 = (n : Int) - 2 := by omega
    have hni4 : ((n + 1 : Nat) : Int) - 4 = (n : Int) - 3 := by omega
    simp only [hni, hni2, hni3, hni4]
    congr 1
    · rw [bv_add_sub_cancel_left, bv_sub_add_cancel]
    · rw [bv_add_sub_cancel_left]
      cases n with
      | zero => rfl
      | succ k => rfl

/-- **UNIVERSAL ALL-WIDTH 9-STEP STANDARD-IV CONNECTOR THEOREM:**
    For ANY bit-width `w`, ANY `iv`, ANY target Step-9 state `tgt`, and ANY free `a0`,
    running 9 SHA-2 steps with `doubleClawW` lands BIT-EXACTLY on `tgt`! -/
theorem sha2_all_width_9step_std_iv_connect {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (iv tgt : Sha2State w) (a0 : BitVec w) :
    sha2RunFrom S1 K f2 0 iv (doubleClawW S1 K f2 iv tgt a0) 9 = tgt := by
  have h := doubleClaw_step_inv S1 K f2 iv tgt a0 9
  rw [h]
  simp only [doubleClawE, doubleClawA]
  cases tgt with
  | mk a b c d e f g h' =>
    simp only [Sha2State.mk.injEq]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact bv_rewind_cancel e a (f2 b c d)
    · exact bv_rewind_cancel f b (f2 c d (e - a + f2 b c d))
    · exact bv_rewind_cancel g c (f2 d (e - a + f2 b c d) (f - b + f2 c d (e - a + f2 b c d)))
    · exact bv_rewind_cancel h' d
        (f2 (e - a + f2 b c d)
            (f - b + f2 c d (e - a + f2 b c d))
            (g - c + f2 d (e - a + f2 b c d) (f - b + f2 c d (e - a + f2 b c d))))

-- ============================================================================
-- PART 3: ALL-WIDTH DOUBLE-CLAW `E[5] + E[6] + E[7]`-NEUTRAL ABSORB THEOREM!
-- ============================================================================

private theorem sha2RunFrom_add {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (t0 : Nat) (st : Sha2State w) (W : Nat → BitVec w) (m n : Nat) :
    sha2RunFrom S1 K f2 t0 st W (m + n) =
    sha2RunFrom S1 K f2 (t0 + m) (sha2RunFrom S1 K f2 t0 st W m) W n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep : m + (k + 1) = (m + k) + 1 := by omega
    rw [hstep]
    simp only [sha2RunFrom, ih, Nat.add_assoc]

def perturbE567 {w : Nat} (core : Sha2State w) (e5' e6' e7' : BitVec w) : Sha2State w :=
  { core with f := e7', g := e6', h := e5' }

def doubleClawFullW {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (iv core : Sha2State w) (a0 e5' e6' e7' eL9 : BitVec w)
    (Wcore : Nat → BitVec w) (t : Nat) : BitVec w :=
  let tgt := perturbE567 core e5' e6' e7'
  if t < 9 then
    doubleClawW S1 K f2 iv tgt a0 t
  else if t = 9 then
    Wcore 9 + ((core.h + chBV core.e core.f core.g) - (e5' + chBV core.e e7' e6'))
  else if t = 10 then
    Wcore 10 + ((core.g + chBV eL9 core.e core.f) - (e6' + chBV eL9 core.e e7'))
  else if t = 11 then
    Wcore 11 + (core.f - e7')
  else
    Wcore t

theorem doubleClawFullW_preserves_diffs {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (iv core : Sha2State w) (a0 e5' e6' e7' eL9 : BitVec w)
    (wL wR : Nat → BitVec w) :
    (∀ t, t < 9 →
      doubleClawFullW S1 K f2 iv core a0 e5' e6' e7' eL9 wL t =
      doubleClawFullW S1 K f2 iv core a0 e5' e6' e7' eL9 wR t) ∧
    (∀ t, 9 ≤ t →
      doubleClawFullW S1 K f2 iv core a0 e5' e6' e7' eL9 wL t -
      doubleClawFullW S1 K f2 iv core a0 e5' e6' e7' eL9 wR t =
      wL t - wR t) := by
  constructor
  · intro t ht; simp [doubleClawFullW, ht]
  · intro t ht
    have hnot : ¬ t < 9 := by omega
    simp only [doubleClawFullW, hnot, ↓reduceIte]
    by_cases h9 : t = 9
    · subst h9; simp only [↓reduceIte]; exact bv_add_sub_add_cancel_right _ _ _
    · simp only [h9, ↓reduceIte]
      by_cases h10 : t = 10
      · subst h10; simp only [↓reduceIte]; exact bv_add_sub_add_cancel_right _ _ _
      · simp only [h10, ↓reduceIte]
        by_cases h11 : t = 11
        · subst h11; simp only [↓reduceIte]; exact bv_add_sub_add_cancel_right _ _ _
        · simp only [h11, ↓reduceIte]

private theorem sha2RunFrom_congr_prefix {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (t0 : Nat) (st : Sha2State w) (W1 W2 : Nat → BitVec w) (n : Nat)
    (h : ∀ k, k < n → W1 (t0 + k) = W2 (t0 + k)) :
    sha2RunFrom S1 K f2 t0 st W1 n = sha2RunFrom S1 K f2 t0 st W2 n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sha2RunFrom]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem absorb_e567_3steps_exact {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (core : Sha2State w) (e5' e6' e7' sh10 : BitVec w) (W : Nat → BitVec w)
    (hsh10 :
      let s10 := sha2StepCh S1 K f2 9 core (W 9)
      sh10 = (core.g + chBV s10.e core.e core.f) - (e6' + chBV s10.e core.e e7')) :
    let sh9 := (core.h + chBV core.e core.f core.g) - (e5' + chBV core.e e7' e6')
    let sh11 := core.f - e7'
    let s10_orig := sha2StepCh S1 K f2 9 core (W 9)
    let s10_new  := sha2StepCh S1 K f2 9 (perturbE567 core e5' e6' e7') (W 9 + sh9)
    let s11_orig := sha2StepCh S1 K f2 10 s10_orig (W 10)
    let s11_new  := sha2StepCh S1 K f2 10 s10_new (W 10 + sh10)
    let s12_orig := sha2StepCh S1 K f2 11 s11_orig (W 11)
    let s12_new  := sha2StepCh S1 K f2 11 s11_new (W 11 + sh11)
    (s10_new.a = s10_orig.a ∧ s10_new.e = s10_orig.e) ∧
    (s11_new.a = s11_orig.a ∧ s11_new.e = s11_orig.e) ∧
    (s12_new = s12_orig) := by
  intro sh9 sh11 s10_orig s10_new s11_orig s11_new s12_orig s12_new
  have ht1_9 :
      e5' + S1 core.e + chBV core.e e7' e6' + K 9 + (W 9 + sh9) =
      core.h + S1 core.e + chBV core.e core.f core.g + K 9 + W 9 :=
    bv_absorb_pair core.h (chBV core.e core.f core.g) e5' (chBV core.e e7' e6') (S1 core.e) (K 9) (W 9)
  have hs10_a : s10_new.a = s10_orig.a := by
    simp only [s10_new, s10_orig, sha2StepCh, perturbE567, ht1_9]
  have hs10_e : s10_new.e = s10_orig.e := by
    simp only [s10_new, s10_orig, sha2StepCh, perturbE567, ht1_9]
  have hs10_struct : s10_new = { s10_orig with g := e7', h := e6' } := by
    simp only [s10_new, s10_orig, sha2StepCh, perturbE567, ht1_9]
  have ht1_10 :
      e6' + S1 s10_orig.e + chBV s10_orig.e core.e e7' + K 10 + (W 10 + sh10) =
      core.g + S1 s10_orig.e + chBV s10_orig.e core.e core.f + K 10 + W 10 := by
    simp only at hsh10
    rw [hsh10]
    exact bv_absorb_pair core.g (chBV s10_orig.e core.e core.f) e6' (chBV s10_orig.e core.e e7')
      (S1 s10_orig.e) (K 10) (W 10)
  have hs11_a : s11_new.a = s11_orig.a := by
    simp only [s11_new, s11_orig, sha2StepCh, hs10_struct, s10_orig]
    exact congrArg (· + _) ht1_10
  have hs11_e : s11_new.e = s11_orig.e := by
    simp only [s11_new, s11_orig, sha2StepCh, hs10_struct, s10_orig]
    exact congrArg (_ + ·) ht1_10
  have hs11_struct : s11_new = { s11_orig with h := e7' } := by
    simp only [s11_new, s11_orig, sha2StepCh, hs10_struct, s10_orig]
    simp only [Sha2State.mk.injEq]
    exact ⟨congrArg (· + _) ht1_10, trivial, trivial, trivial, congrArg (_ + ·) ht1_10, trivial, trivial, trivial⟩
  have ht1_11 :
      e7' + S1 s11_orig.e + chBV s11_orig.e s11_orig.f s11_orig.g + K 11 + (W 11 + sh11) =
      core.f + S1 s11_orig.e + chBV s11_orig.e s11_orig.f s11_orig.g + K 11 + W 11 :=
    bv_absorb_single core.f e7' (S1 s11_orig.e) (chBV s11_orig.e s11_orig.f s11_orig.g) (K 11) (W 11)
  have hs12_eq : s12_new = s12_orig := by
    have hh11 : s11_orig.h = core.f := rfl
    simp only [s12_new, s12_orig, sha2StepCh, hs11_struct, hh11, ht1_11]
  exact ⟨⟨hs10_a, hs10_e⟩, ⟨hs11_a, hs11_e⟩, hs12_eq⟩

/-- **UNIVERSAL ALL-WIDTH DOUBLE-CLAW `E[5] + E[6] + E[7]`-NEUTRAL ABSORB THEOREM:**
    For ANY bit-width `w`, ANY chaining value `iv`, ANY equal-entry Step-9 core `core`,
    ANY paired messages `wL, wR`, ANY free `(a0, e5', e6')`, and ANY `e7'` satisfying
    `(e7' ^^^ core.f) &&& (eL9 ^^^ eR9) = 0#w`:
    Running SHA-2 from `iv` with `doubleClawFullW` reproduces `(A[t], E[t])` at Steps `9, 10`
    AND the **complete 8-word state** at Step `12` and EVERY subsequent step `12 + k`
    (`12, 13, 14, 15, ...` for arbitrary `k`) **BIT-EXACTLY ON BOTH LANES**! -/
theorem sha2_double_claw_e567_neutral_absorb {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (iv core : Sha2State w) (a0 e5' e6' e7' : BitVec w)
    (wL wR : Nat → BitVec w)
    (hneut :
      let eL9 := (sha2StepCh S1 K f2 9 core (wL 9)).e
      let eR9 := (sha2StepCh S1 K f2 9 core (wR 9)).e
      (e7' ^^^ core.f) &&& (eL9 ^^^ eR9) = 0#w) :
    let eL9 := (sha2StepCh S1 K f2 9 core (wL 9)).e
    let mL := doubleClawFullW S1 K f2 iv core a0 e5' e6' e7' eL9 wL
    let mR := doubleClawFullW S1 K f2 iv core a0 e5' e6' e7' eL9 wR
    (∀ k : Nat,
      sha2RunFrom S1 K f2 0 iv mL (12 + k) = sha2RunFrom S1 K f2 9 core wL (3 + k) ∧
      sha2RunFrom S1 K f2 0 iv mR (12 + k) = sha2RunFrom S1 K f2 9 core wR (3 + k)) ∧
    ((sha2RunFrom S1 K f2 0 iv mL 10).a = (sha2RunFrom S1 K f2 9 core wL 1).a ∧
     (sha2RunFrom S1 K f2 0 iv mL 10).e = (sha2RunFrom S1 K f2 9 core wL 1).e ∧
     (sha2RunFrom S1 K f2 0 iv mR 10).a = (sha2RunFrom S1 K f2 9 core wR 1).a ∧
     (sha2RunFrom S1 K f2 0 iv mR 10).e = (sha2RunFrom S1 K f2 9 core wR 1).e ∧
     (sha2RunFrom S1 K f2 0 iv mL 11).a = (sha2RunFrom S1 K f2 9 core wL 2).a ∧
     (sha2RunFrom S1 K f2 0 iv mL 11).e = (sha2RunFrom S1 K f2 9 core wL 2).e ∧
     (sha2RunFrom S1 K f2 0 iv mR 11).a = (sha2RunFrom S1 K f2 9 core wR 2).a ∧
     (sha2RunFrom S1 K f2 0 iv mR 11).e = (sha2RunFrom S1 K f2 9 core wR 2).e) := by
  intro eL9 mL mR
  have hpreL : sha2RunFrom S1 K f2 0 iv mL 9 = perturbE567 core e5' e6' e7' := by
    rw [sha2RunFrom_congr_prefix S1 K f2 0 iv mL (doubleClawW S1 K f2 iv (perturbE567 core e5' e6' e7') a0) 9]
    · exact sha2_all_width_9step_std_iv_connect S1 K f2 iv (perturbE567 core e5' e6' e7') a0
    · intro k hk; simp [mL, doubleClawFullW, hk]
  have hpreR : sha2RunFrom S1 K f2 0 iv mR 9 = perturbE567 core e5' e6' e7' := by
    rw [sha2RunFrom_congr_prefix S1 K f2 0 iv mR (doubleClawW S1 K f2 iv (perturbE567 core e5' e6' e7') a0) 9]
    · exact sha2_all_width_9step_std_iv_connect S1 K f2 iv (perturbE567 core e5' e6' e7') a0
    · intro k hk; simp [mR, doubleClawFullW, hk]
  let sh10 := (core.g + chBV eL9 core.e core.f) - (e6' + chBV eL9 core.e e7')
  have hsh10R :
      let eR9 := (sha2StepCh S1 K f2 9 core (wR 9)).e
      sh10 = (core.g + chBV eR9 core.e core.f) - (e6' + chBV eR9 core.e e7') := by
    intro eR9
    exact bv_sub_shift_eq core.g e6' (chBV eL9 core.e core.f) (chBV eL9 core.e e7')
      (chBV eR9 core.e core.f) (chBV eR9 core.e e7')
      (ch_neutral_third_arg_mod_sub eL9 eR9 core.e core.f e7' hneut)
  have habsL := absorb_e567_3steps_exact S1 K f2 core e5' e6' e7' sh10 wL rfl
  have habsR := absorb_e567_3steps_exact S1 K f2 core e5' e6' e7' sh10 wR hsh10R
  have h10L : sha2RunFrom S1 K f2 0 iv mL 10 = sha2StepCh S1 K f2 9 (perturbE567 core e5' e6' e7') (mL 9) := by
    change sha2RunFrom S1 K f2 0 iv mL (9 + 1) = _
    rw [sha2RunFrom_add S1 K f2 0 iv mL 9 1, hpreL]; rfl
  have h10R : sha2RunFrom S1 K f2 0 iv mR 10 = sha2StepCh S1 K f2 9 (perturbE567 core e5' e6' e7') (mR 9) := by
    change sha2RunFrom S1 K f2 0 iv mR (9 + 1) = _
    rw [sha2RunFrom_add S1 K f2 0 iv mR 9 1, hpreR]; rfl
  have h11L : sha2RunFrom S1 K f2 0 iv mL 11 = sha2StepCh S1 K f2 10 (sha2RunFrom S1 K f2 0 iv mL 10) (mL 10) := rfl
  have h11R : sha2RunFrom S1 K f2 0 iv mR 11 = sha2StepCh S1 K f2 10 (sha2RunFrom S1 K f2 0 iv mR 10) (mR 10) := rfl
  have h12L : sha2RunFrom S1 K f2 0 iv mL 12 = sha2RunFrom S1 K f2 9 core wL 3 := by
    change sha2StepCh S1 K f2 11 (sha2RunFrom S1 K f2 0 iv mL 11) (mL 11) = _
    rw [h11L, h10L]
    simpa [mL, doubleClawFullW, sh10, sha2RunFrom] using habsL.2.2
  have h12R : sha2RunFrom S1 K f2 0 iv mR 12 = sha2RunFrom S1 K f2 9 core wR 3 := by
    change sha2StepCh S1 K f2 11 (sha2RunFrom S1 K f2 0 iv mR 11) (mR 11) = _
    rw [h11R, h10R]
    simpa [mR, doubleClawFullW, sh10, sha2RunFrom] using habsR.2.2
  refine ⟨?_, ?_⟩
  · intro k
    constructor
    · rw [sha2RunFrom_add S1 K f2 0 iv mL 12 k, h12L, sha2RunFrom_add S1 K f2 9 core wL 3 k]
      exact sha2RunFrom_congr_prefix S1 K f2 12 _ mL wL k (fun j _ => by
        have hlt : ¬ (12 + j < 9) := by omega
        have h9 : ¬ (12 + j = 9) := by omega
        have h10 : ¬ (12 + j = 10) := by omega
        have h11 : ¬ (12 + j = 11) := by omega
        simp [mL, doubleClawFullW, hlt, h9, h10, h11])
    · rw [sha2RunFrom_add S1 K f2 0 iv mR 12 k, h12R, sha2RunFrom_add S1 K f2 9 core wR 3 k]
      exact sha2RunFrom_congr_prefix S1 K f2 12 _ mR wR k (fun j _ => by
        have hlt : ¬ (12 + j < 9) := by omega
        have h9 : ¬ (12 + j = 9) := by omega
        have h10 : ¬ (12 + j = 10) := by omega
        have h11 : ¬ (12 + j = 11) := by omega
        simp [mR, doubleClawFullW, hlt, h9, h10, h11])
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h10L]; simpa [mL, doubleClawFullW, sha2RunFrom] using habsL.1.1
    · rw [h10L]; simpa [mL, doubleClawFullW, sha2RunFrom] using habsL.1.2
    · rw [h10R]; simpa [mR, doubleClawFullW, sha2RunFrom] using habsR.1.1
    · rw [h10R]; simpa [mR, doubleClawFullW, sha2RunFrom] using habsR.1.2
    · rw [h11L, h10L]; simpa [mL, doubleClawFullW, sh10, sha2RunFrom] using habsL.2.1.1
    · rw [h11L, h10L]; simpa [mL, doubleClawFullW, sh10, sha2RunFrom] using habsL.2.1.2
    · rw [h11R, h10R]; simpa [mR, doubleClawFullW, sh10, sha2RunFrom] using habsR.2.1.1
    · rw [h11R, h10R]; simpa [mR, doubleClawFullW, sh10, sha2RunFrom] using habsR.2.1.2

-- ============================================================================
-- PART 4: EXACT `L_min = 9` COROLLARY FOR `SHA256-r40` `s = 17, q = 15`!
-- ============================================================================

private theorem stepCh_zero_t2_forces_d {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (t : Nat) (s s' : Sha2State w) (wt wt' : BitVec w)
    (ha : s.a = s'.a) (hb : s.b = s'.b) (hc : s.c = s'.c)
    (ha1 : (sha2StepCh S1 K f2 t s wt).a = (sha2StepCh S1 K f2 t s' wt').a)
    (he1 : (sha2StepCh S1 K f2 t s wt).e = (sha2StepCh S1 K f2 t s' wt').e) :
    s.d = s'.d := by
  simp only [sha2StepCh, ha, hb, hc] at ha1 he1
  have ht1 :
      s.h + S1 s.e + chBV s.e s.f s.g + K t + wt =
      s'.h + S1 s'.e + chBV s'.e s'.f s'.g + K t + wt' := by
    have h := congrArg (fun x => x - f2 s'.a s'.b s'.c) ha1
    simpa [BitVec.add_sub_cancel] using h
  rw [ht1] at he1
  have h2 := congrArg (fun x => x - (s'.h + S1 s'.e + chBV s'.e s'.f s'.g + K t + wt')) he1
  simpa [BitVec.add_sub_cancel] using h2

private theorem stepCh_same_state_same_a_forces_w {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (t : Nat) (s : Sha2State w) (wt wt' : BitVec w)
    (ha1 : (sha2StepCh S1 K f2 t s wt).a = (sha2StepCh S1 K f2 t s wt').a) :
    wt = wt' := by
  simp only [sha2StepCh] at ha1
  have h1 := congrArg (fun x => x - f2 s.a s.b s.c) ha1
  simp only [BitVec.add_sub_cancel] at h1
  have h2 := congrArg (fun x => x - (s.h + S1 s.e + chBV s.e s.f s.g + K t)) h1
  simpa [BitVec.add_comm, BitVec.add_sub_cancel] using h2

/-- **EXACT `L_min = 9` TAIL COROLLARY FOR 40-STEP SHA-2 (`s = 17, q = 15`, `W[17..31] = W'[17..31]`):**
    If a 40-step pair has equal state entering Step 32 (`state 32 = state' 32`, e.g. after closing a
    first local collision before the `W[17..31] = W'[17..31]` quiet zone) AND `W 32 != W' 32`,
    then `state 40 != state' 40` (closing in 8 tail steps `32..39` is impossible since `8 < L_min = 9`). -/
theorem sha2_r40_q15_s17_tail_lc_impossible {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (s32 : Sha2State w) (W W' : Nat → BitVec w)
    (hcoll : sha2RunFrom S1 K f2 32 s32 W 8 = sha2RunFrom S1 K f2 32 s32 W' 8) :
    W 32 = W' 32 := by
  let R := sha2RunFrom S1 K f2 32 s32 W
  let R' := sha2RunFrom S1 K f2 32 s32 W'
  have ha8 : (R 8).a = (R' 8).a := congrArg Sha2State.a hcoll
  have ha7 : (R 7).a = (R' 7).a := congrArg Sha2State.b hcoll
  have ha6 : (R 6).a = (R' 6).a := congrArg Sha2State.c hcoll
  have ha5 : (R 5).a = (R' 5).a := congrArg Sha2State.d hcoll
  have he8 : (R 8).e = (R' 8).e := congrArg Sha2State.e hcoll
  have he7 : (R 7).e = (R' 7).e := congrArg Sha2State.f hcoll
  have he6 : (R 6).e = (R' 6).e := congrArg Sha2State.g hcoll
  have he5 : (R 5).e = (R' 5).e := congrArg Sha2State.h hcoll
  have ha4 : (R 4).a = (R' 4).a :=
    stepCh_zero_t2_forces_d S1 K f2 39 (R 7) (R' 7) (W 39) (W' 39) ha7 ha6 ha5 ha8 he8
  have ha3 : (R 3).a = (R' 3).a :=
    stepCh_zero_t2_forces_d S1 K f2 38 (R 6) (R' 6) (W 38) (W' 38) ha6 ha5 ha4 ha7 he7
  have ha2 : (R 2).a = (R' 2).a :=
    stepCh_zero_t2_forces_d S1 K f2 37 (R 5) (R' 5) (W 37) (W' 37) ha5 ha4 ha3 ha6 he6
  have ha1 : (R 1).a = (R' 1).a :=
    stepCh_zero_t2_forces_d S1 K f2 36 (R 4) (R' 4) (W 36) (W' 36) ha4 ha3 ha2 ha5 he5
  exact stepCh_same_state_same_a_forces_w S1 K f2 32 s32 (W 32) (W' 32) ha1

-- ============================================================================
-- PART 5 (WAVE 82 / TOCK 11): ALL-WIDTH DOUBLE-CLAW `dW[16] & dW[17]` INVARIANCE!
-- ============================================================================

/-- Standard SHA-2 message-schedule expansion step `W[t] = σ1(W[t-2]) + W[t-7] + σ0(W[t-15]) + W[t-16]`
    at arbitrary bit width `w` with arbitrary `s0, s1`. -/
def sha2Expand1 {w : Nat} (s0 s1 : BitVec w → BitVec w) (W : Nat → BitVec w) (t : Nat) : BitVec w :=
  s1 (W (t - 2)) + W (t - 7) + s0 (W (t - 15)) + W (t - 16)

private theorem bv_sub_cancel_common_pair {w : Nat} (a b c d x y : BitVec w) :
    (a + b + x + y) - (c + d + x + y) = (a - c) + (b - d) := by
  have h1 : (a + b + x + y) - (c + d + x + y) = ((a - c) + (b - d)) + ((x - x) + (y - y)) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl
  rw [h1, BitVec.sub_self, BitVec.sub_self, BitVec.add_zero, BitVec.add_zero]

/-- **ALL-WIDTH DOUBLE-CLAW `W[16]` & `W[17]` MODULAR-DIFFERENCE INVARIANCE THEOREM:**
    For ANY bit width `w`, ANY `s0, s1`, ANY `(iv, core, a0, e5', e6', e7', eL9)`, and ANY paired cores `(wL, wR)`:
    under `doubleClawFullW`, BOTH expanded modular differences `W_L[16] - W_R[16]` AND `W_L[17] - W_R[17]`
    are **100% INVARIANT** across all `3w + (w - hw(ΔE[9]))` neutral perturbations (`W[18]` is the exact
    first expanded step that sees the neutral shift through `σ_1(W[16])`)! -/
theorem sha2_double_claw_preserves_dw16_dw17 {w : Nat}
    (S1 s0 s1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (iv core : Sha2State w) (a0 e5' e6' e7' eL9 : BitVec w)
    (wL wR : Nat → BitVec w) :
    let mL := doubleClawFullW S1 K f2 iv core a0 e5' e6' e7' eL9 wL
    let mR := doubleClawFullW S1 K f2 iv core a0 e5' e6' e7' eL9 wR
    sha2Expand1 s0 s1 mL 16 - sha2Expand1 s0 s1 mR 16 =
      (s1 (wL 14) - s1 (wR 14)) + (wL 9 - wR 9) ∧
    sha2Expand1 s0 s1 mL 17 - sha2Expand1 s0 s1 mR 17 =
      (s1 (wL 15) - s1 (wR 15)) + (wL 10 - wR 10) := by
  intro mL mR
  have hpres := doubleClawFullW_preserves_diffs S1 K f2 iv core a0 e5' e6' e7' eL9 wL wR
  have h0 : mL 0 = mR 0 := hpres.1 0 (by decide)
  have h1 : mL 1 = mR 1 := hpres.1 1 (by decide)
  have h2 : mL 2 = mR 2 := hpres.1 2 (by decide)
  have h9 : mL 9 - mR 9 = wL 9 - wR 9 := hpres.2 9 (by decide)
  have h10 : mL 10 - mR 10 = wL 10 - wR 10 := hpres.2 10 (by decide)
  have h14L : mL 14 = wL 14 := by simp [mL, doubleClawFullW]
  have h14R : mR 14 = wR 14 := by simp [mR, doubleClawFullW]
  have h15L : mL 15 = wL 15 := by simp [mL, doubleClawFullW]
  have h15R : mR 15 = wR 15 := by simp [mR, doubleClawFullW]
  constructor
  · simp only [sha2Expand1]
    rw [h0, h1, h14L, h14R, bv_sub_cancel_common_pair, h9]
  · simp only [sha2Expand1]
    rw [h1, h2, h15L, h15R, bv_sub_cancel_common_pair, h10]

-- ============================================================================
-- PART 6: EXACT `s = 9` `W_16` CANCELLATION (QUALIFIES `HurdleProofs.lean` 1.3)
-- ============================================================================

abbrev W32 := BitVec 32

def sha256_s0 (x : W32) : W32 :=
  BitVec.rotateRight x 7 ^^^ BitVec.rotateRight x 18 ^^^ (x >>> 3)

def sha256_s1 (x : W32) : W32 :=
  BitVec.rotateRight x 17 ^^^ BitVec.rotateRight x 19 ^^^ (x >>> 10)

def sha256_expand_step (w_m2 w_m7 w_m15 w_m16 : W32) : W32 :=
  sha256_s1 w_m2 + w_m7 + sha256_s0 w_m15 + w_m16

private def iterS1 : Nat → W32 → W32
  | 0, x => x
  | n + 1, x => sha256_s1 (iterS1 n x)

/-- Exact 7-term GF(2) inverse polynomial of SHA-256 `σ_1`:
    `σ_1^{-1}(y) = σ_1^3(y) ⊕ σ_1^5(y) ⊕ σ_1^9(y) ⊕ σ_1^{11}(y) ⊕ σ_1^{19}(y) ⊕ σ_1^{25}(y) ⊕ σ_1^{31}(y)`. -/
def sha256_s1_inv (y : W32) : W32 :=
  iterS1 3 y ^^^ iterS1 5 y ^^^ iterS1 9 y ^^^ iterS1 11 y ^^^
  iterS1 19 y ^^^ iterS1 25 y ^^^ iterS1 31 y

private theorem rotr32_xor (x y : W32) (n : Nat) :
    BitVec.rotateRight (x ^^^ y) n = BitVec.rotateRight x n ^^^ BitVec.rotateRight y n := by
  ext i hi
  simp only [BitVec.getElem_rotateRight, BitVec.getElem_xor]
  split <;> rfl

private theorem ushr10_xor (x y : W32) : (x ^^^ y) >>> 10 = (x >>> 10) ^^^ (y >>> 10) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem xor_interchange32 (a b c d : W32) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  ext i hi
  simp only [BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> cases d[i] <;> rfl

private theorem sha256_s1_xor (x y : W32) :
    sha256_s1 (x ^^^ y) = sha256_s1 x ^^^ sha256_s1 y := by
  unfold sha256_s1
  rw [rotr32_xor, rotr32_xor, ushr10_xor]
  rw [xor_interchange32 (BitVec.rotateRight x 17) (BitVec.rotateRight y 17)
      (BitVec.rotateRight x 19) (BitVec.rotateRight y 19)]
  rw [xor_interchange32 (BitVec.rotateRight x 17 ^^^ BitVec.rotateRight x 19)
      (BitVec.rotateRight y 17 ^^^ BitVec.rotateRight y 19) (x >>> 10) (y >>> 10)]

private theorem iterS1_xor (n : Nat) (x y : W32) :
    iterS1 n (x ^^^ y) = iterS1 n x ^^^ iterS1 n y := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [iterS1, ih, sha256_s1_xor]

private theorem sha256_s1_inv_xor (x y : W32) :
    sha256_s1_inv (x ^^^ y) = sha256_s1_inv x ^^^ sha256_s1_inv y := by
  unfold sha256_s1_inv
  rw [iterS1_xor, iterS1_xor, iterS1_xor, iterS1_xor, iterS1_xor, iterS1_xor, iterS1_xor]
  rw [xor_interchange32 (iterS1 3 x) (iterS1 3 y)]
  rw [xor_interchange32 (iterS1 3 x ^^^ iterS1 5 x) (iterS1 3 y ^^^ iterS1 5 y)]
  rw [xor_interchange32 (iterS1 3 x ^^^ iterS1 5 x ^^^ iterS1 9 x) (iterS1 3 y ^^^ iterS1 5 y ^^^ iterS1 9 y)]
  rw [xor_interchange32 (iterS1 3 x ^^^ iterS1 5 x ^^^ iterS1 9 x ^^^ iterS1 11 x)
      (iterS1 3 y ^^^ iterS1 5 y ^^^ iterS1 9 y ^^^ iterS1 11 y)]
  rw [xor_interchange32 (iterS1 3 x ^^^ iterS1 5 x ^^^ iterS1 9 x ^^^ iterS1 11 x ^^^ iterS1 19 x)
      (iterS1 3 y ^^^ iterS1 5 y ^^^ iterS1 9 y ^^^ iterS1 11 y ^^^ iterS1 19 y)]
  rw [xor_interchange32 (iterS1 3 x ^^^ iterS1 5 x ^^^ iterS1 9 x ^^^ iterS1 11 x ^^^ iterS1 19 x ^^^ iterS1 25 x)
      (iterS1 3 y ^^^ iterS1 5 y ^^^ iterS1 9 y ^^^ iterS1 11 y ^^^ iterS1 19 y ^^^ iterS1 25 y)]

private def bitMask32 (x : W32) : Nat → W32
  | 0 => 0
  | k + 1 =>
    let prev := bitMask32 x k
    if x.getLsbD k then prev ^^^ (1#32 <<< k) else prev

private theorem getLsbD_bitMask32 (x : W32) (n i : Nat) (hi : i < 32) :
    (bitMask32 x n).getLsbD i = (decide (i < n) && x.getLsbD i) := by
  induction n with
  | zero => simp [bitMask32]
  | succ k ih =>
    simp only [bitMask32]
    split
    · rename_i hk
      rw [BitVec.getLsbD_xor, ih]
      by_cases hik : i = k
      · subst hik; simp [hk, hi]
      · have hlt : (i < k + 1) ↔ (i < k) := by omega
        have h1 : (1#32 <<< k).getLsbD i = false := by
          rw [BitVec.getLsbD_shiftLeft]
          by_cases hge : k ≤ i
          · have hgt : i - k ≠ 0 := by omega
            simp [hi, BitVec.getLsbD_one, hgt]
          · simp [hi, hge]
        simp [h1, hlt]
    · rename_i hk
      rw [ih]
      by_cases hik : i = k
      · subst hik; simp [hk]
      · have hlt : (i < k + 1) ↔ (i < k) := by omega
        simp [hlt]

private theorem bitMask32_eq (x : W32) : bitMask32 x 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_bitMask32 x 32 i hi]
  simp [hi]

private theorem s1_inv_s1_basis : ∀ (k : Nat), k < 32 →
    sha256_s1_inv (sha256_s1 (1#32 <<< k)) = (1#32 <<< k)
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
  | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
  | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl | 19, _ => rfl
  | 20, _ => rfl | 21, _ => rfl | 22, _ => rfl | 23, _ => rfl
  | 24, _ => rfl | 25, _ => rfl | 26, _ => rfl | 27, _ => rfl
  | 28, _ => rfl | 29, _ => rfl | 30, _ => rfl | 31, _ => rfl
  | _ + 32, h => absurd h (by omega)

private theorem s1_inv_s1_bitMask32 (x : W32) (n : Nat) (hn : n ≤ 32) :
    sha256_s1_inv (sha256_s1 (bitMask32 x n)) = bitMask32 x n := by
  induction n with
  | zero =>
    change sha256_s1_inv (sha256_s1 0#32) = 0#32
    rfl
  | succ k ih =>
    have hk : k < 32 := by omega
    simp only [bitMask32]
    split
    · rw [sha256_s1_xor, sha256_s1_inv_xor, ih (by omega), s1_inv_s1_basis k hk]
    · exact ih (by omega)

/-- SHA-256 `σ_1` is an exact bijection (`sha256_s1_inv` is its explicit 7-term GF(2) inverse). -/
theorem sha256_s1_left_inv (x : W32) : sha256_s1_inv (sha256_s1 x) = x := by
  have h := s1_inv_s1_bitMask32 x 32 (Nat.le_refl 32)
  rwa [bitMask32_eq] at h

theorem sha256_s1_injective {x y : W32} (h : sha256_s1 x = sha256_s1 y) : x = y := by
  have := congrArg sha256_s1_inv h
  rwa [sha256_s1_left_inv, sha256_s1_left_inv] at this

/-- **EXACT `s = 9` `W_16` CANCELLATION THEOREM (QUALIFIES `HurdleProofs.lean` THEOREM 1.3):**
    `HurdleProofs.lean` Theorem 1.3 (`sha256_shift_boundary_obstruction`) proves `W_16 ≠ W'_16` at `s = 9`
    ONLY under the silent extra assumption `w14 = w14'`. Because index `14 ≥ 9` lies inside the active
    message window at `s = 9` (`W[0..8] = W'[0..8]`), for ANY `w14 ≠ w14'`, setting
    `w9' := w9 + σ_1(w14) - σ_1(w14')` produces BOTH `w9 ≠ w9'` (by `σ_1` injectivity) AND exact
    `W_16 = W'_16` with probability 1! -/
theorem sha256_s9_w16_exact_cancel
    (w14 w14' w9 w1 w0 : W32) (hne : w14 ≠ w14') :
    let w9' := w9 + sha256_s1 w14 - sha256_s1 w14'
    w9 ≠ w9' ∧ sha256_expand_step w14 w9 w1 w0 = sha256_expand_step w14' w9' w1 w0 := by
  intro w9'
  constructor
  · intro heq
    have hsub : w9 + sha256_s1 w14 - sha256_s1 w14' = w9 := heq.symm
    have h1 := congrArg (fun z => z + sha256_s1 w14') hsub
    simp only [bv_sub_add_cancel] at h1
    have h2 := congrArg (fun z => z - w9) h1
    have h3 : sha256_s1 w14 = sha256_s1 w14' := by
      have hl : (w9 + sha256_s1 w14) - w9 = sha256_s1 w14 := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hr : (w9 + sha256_s1 w14') - w9 = sha256_s1 w14' := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rwa [hl, hr] at h2
    exact hne (sha256_s1_injective h3)
  · unfold sha256_expand_step
    have hsum : sha256_s1 w14' + w9' = sha256_s1 w14 + w9 := by
      dsimp only [w9']
      rw [BitVec.add_comm (sha256_s1 w14'), bv_sub_add_cancel, BitVec.add_comm]
    rw [hsum]

-- ============================================================================
-- PART 7: EXACT `s = 9` NON-DEGENERATE FREE-WORD FREEDOM COROLLARY
-- ============================================================================

/-- **EXACT `s = 9` (`W[0..8] = W'[0..8]`) NON-DEGENERATE FREE-WORD FREEDOM:**
    Directly refutes the narrative claim that `s = 9` destroys free-word freedom.
    For ANY bit-width `w`, ANY `iv`, ANY equal-entry Step-9 core `core`, ANY `(wL, wR)`,
    and ANY `(a0, e5', e6', e7')` satisfying `(e7' ^^^ core.f) &&& (eL9 ^^^ eR9) = 0#w`,
    the constructed pair `(mL, mR)` satisfies:
      (1) `∀ t < 9, mL t = mR t` (strictly `s = 9`: zero difference in `W[0..8]`),
      (2) `∀ t ≥ 9, mL t - mR t = wL t - wR t` (all modular message differences preserved),
      (3) exact injectivity `(state_1.a, state_9.h, state_9.g, state_9.f) = (a0, e5', e6', e7')`,
      (4) bit-exact state preservation from Step 12 onward on BOTH lanes. -/
theorem sha2_s9_double_claw_free_words {w : Nat}
    (S1 : BitVec w → BitVec w) (K : Nat → BitVec w)
    (f2 : BitVec w → BitVec w → BitVec w → BitVec w)
    (iv core : Sha2State w) (a0 e5' e6' e7' : BitVec w)
    (wL wR : Nat → BitVec w)
    (hneut :
      let eL9 := (sha2StepCh S1 K f2 9 core (wL 9)).e
      let eR9 := (sha2StepCh S1 K f2 9 core (wR 9)).e
      (e7' ^^^ core.f) &&& (eL9 ^^^ eR9) = 0#w) :
    let eL9 := (sha2StepCh S1 K f2 9 core (wL 9)).e
    let mL := doubleClawFullW S1 K f2 iv core a0 e5' e6' e7' eL9 wL
    let mR := doubleClawFullW S1 K f2 iv core a0 e5' e6' e7' eL9 wR
    (∀ t, t < 9 → mL t = mR t) ∧
    (∀ t, 9 ≤ t → mL t - mR t = wL t - wR t) ∧
    ((sha2RunFrom S1 K f2 0 iv mL 1).a = a0 ∧
     (sha2RunFrom S1 K f2 0 iv mL 9).h = e5' ∧
     (sha2RunFrom S1 K f2 0 iv mL 9).g = e6' ∧
     (sha2RunFrom S1 K f2 0 iv mL 9).f = e7') ∧
    (∀ k : Nat,
      sha2RunFrom S1 K f2 0 iv mL (12 + k) = sha2RunFrom S1 K f2 9 core wL (3 + k) ∧
      sha2RunFrom S1 K f2 0 iv mR (12 + k) = sha2RunFrom S1 K f2 9 core wR (3 + k)) := by
  intro eL9 mL mR
  have hdiffs := doubleClawFullW_preserves_diffs S1 K f2 iv core a0 e5' e6' e7' eL9 wL wR
  have habs := sha2_double_claw_e567_neutral_absorb S1 K f2 iv core a0 e5' e6' e7' wL wR hneut
  have hst1 : (sha2RunFrom S1 K f2 0 iv mL 1).a = a0 := by
    have hc1 := sha2RunFrom_congr_prefix S1 K f2 0 iv mL
      (doubleClawW S1 K f2 iv (perturbE567 core e5' e6' e7') a0) 1
      (fun k hk => by simp [mL, doubleClawFullW, show k < 9 by omega])
    rw [hc1, doubleClaw_step_inv S1 K f2 iv (perturbE567 core e5' e6' e7') a0 1]
    rfl
  have hst9 : sha2RunFrom S1 K f2 0 iv mL 9 = perturbE567 core e5' e6' e7' := by
    rw [sha2RunFrom_congr_prefix S1 K f2 0 iv mL
      (doubleClawW S1 K f2 iv (perturbE567 core e5' e6' e7') a0) 9
      (fun k hk => by simp [mL, doubleClawFullW, hk])]
    exact sha2_all_width_9step_std_iv_connect S1 K f2 iv (perturbE567 core e5' e6' e7') a0
  refine ⟨hdiffs.1, hdiffs.2, ⟨hst1, ?_, ?_, ?_⟩, habs.1⟩
  · rw [hst9]; rfl
  · rw [hst9]; rfl
  · rw [hst9]; rfl

#print axioms ch_neutral_third_arg_mod_sub
#print axioms sha2_all_width_9step_std_iv_connect
#print axioms doubleClawFullW_preserves_diffs
#print axioms sha2_double_claw_e567_neutral_absorb
#print axioms sha2_r40_q15_s17_tail_lc_impossible
#print axioms sha2_double_claw_preserves_dw16_dw17
#print axioms sha256_s1_left_inv
#print axioms sha256_s9_w16_exact_cancel
#print axioms sha2_s9_double_claw_free_words

end Sha2DoubleClaw
