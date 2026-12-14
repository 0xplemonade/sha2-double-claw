# sha2-double-claw

Machine-checked Lean 4 formalization and independent FIPS-180-4 verifier for the **SHA-2 Double-Claw + Neutral `E[5..7]` Absorption** standard-IV lifting mechanism.

> **How We Found It — Built Directly Out of [`0xplemonade/shaman`](https://github.com/0xplemonade/shaman):**
> **`shaman` is the main reason we discovered the Double-Claw.** Because `shaman`'s exact 4-bit pair-domain propagator, assumption-core refutation (`--assume`), and rapid semi-free-start (SFS) core search let us test prefix-freedom and carry-absorption hypotheses in seconds rather than hours, we were able to isolate the exact `E[5..7]` neutral-absorption and `A[0]`-free step-rewinding degrees of freedom on step-reduced SHA-256, verify them empirically on live cores, and then prove them symbolically for all bit widths `w` in Lean 4.

---

## Overview: How `shaman` and Double-Claw Fit Together

Standard-IV collision search on step-reduced SHA-256 naturally factors into two stages:

1. **Semi-Free-Start (SFS) Core Discovery (`shaman` + `trail-rs`):**
   Use [`0xplemonade/shaman`](https://github.com/0xplemonade/shaman) to search for and certify a semi-free-start differential core starting at step `s` (e.g., `s = 8` or `s = 9`) where message prefix words `W[0..s-1]` are identical across both lanes and `shaman`'s exact 4-bit pair-domain propagator verifies all bit-slice and modular-addition carry constraints (plus `tools/prune_firststep.py` to strip dead prefix steps `0..s-1`).
2. **Standard-IV Algebraic Lift (Double-Claw + Neutral `E[5..7]` Absorption):**
   Lift an equal-entry Step-9 (`s = 9`) SFS core back to the fixed SHA-256 standard IV (or any target chaining value `iv`) while keeping `W[0..8]` identical across both lanes, preserving every modular message difference `W_L[t] - W_R[t]` (`t >= 9`), preserving expanded `dW[16]` and `dW[17]`, and reproducing **both lanes bit-for-bit from Step 12 onward**.

### Why This Beats the Classic `s = 8` Free-Word Wall

A common structural assumption in SHA-256 standard-IV lifting is that shifting the active local collision from `s = 8` to `s = 9` (`W[0..8] = W'[0..8]`) eliminates free-word claw freedom (because connecting `iv` to an 8-word state `S_9` consumes 8 of the 9 prefix message words).

The **Double-Claw + Neutral `E[5..7]` Absorption** construction shows that **up to `4w` simultaneous free bits** (`<= 128` bits on SHA-256, `<= 256` bits on SHA-512) remain available at `s = 9`:

- **Free `A[0]` (`w` bits):** Choosing `A[0] = a_0` freely determines `A[4..1]` by exact algebraic rewind from the target Step-9 state `tgt`, and forward-solves `W[0..8]` so that `sha2Run(iv, W, 9) = tgt` identically (`sha2_all_width_9step_std_iv_connect`).
- **Neutral `E[5]`, `E[6]` (`2w` bits):** Perturbing `(E[5], E[6]) -> (e_5', e_6')` in `tgt` is completely absorbed by common shifts `(sh_9, sh_10)` added to both `W_L[9..10]` and `W_R[9..10]` without altering `T_1[9..10]`, `W_L[9..10] - W_R[9..10]`, or any state from Step 12 onward.
- **Disjoint-Support Neutral `E[7]` (`w - hw(E_L[9] ^ E_R[9])` bits):** Whenever `(e_7' ^ E[7]) & (E_L[9] ^ E_R[9]) = 0`, the bitwise `Ch` difference satisfies exact modular invariance with **zero cross-bit borrow leakage** (`ch_neutral_third_arg_mod_sub`):
  $$\mathrm{Ch}(E_L[9], E[8], e_7') - \mathrm{Ch}(E_L[9], E[8], E[7]) \equiv \mathrm{Ch}(E_R[9], E[8], e_7') - \mathrm{Ch}(E_R[9], E[8], E[7]) \pmod{2^w}$$
  so common shifts on `W[9..11]` absorb `e_7'` identically on **both** lanes simultaneously (`sha2_double_claw_e567_neutral_absorb`).
- **Exact `dW[16]` / `dW[17]` Invariance & `W[16]` Cancellation:** Because `m_L[0..8] = m_R[0..8]` and the absorption shifts on `W[9..11]` are identical on both lanes, both expanded modular differences `dW[16]` and `dW[17]` remain 100% invariant (`sha2_double_claw_preserves_dw16_dw17`), and for any `w_14 != w_14'`, setting `w_9' = w_9 + sigma_1(w_14) - sigma_1(w_14')` forces `w_9 != w_9'` (by `sigma_1` bijectivity) and `W[16] = W'[16]` with probability `1` (`sha256_s9_w16_exact_cancel`).

---

## Machine-Checked Lean 4 Proofs (`proofs/Sha2DoubleClaw.lean`)

Zero external dependencies, zero `sorry`, zero `bv_decide`, zero `native_decide` — verified directly by the Lean 4 kernel:

| Theorem | Scope | Statement |
|---|---|---|
| `ch_neutral_third_arg_mod_sub` | All widths `w` | Disjoint-support `Ch` third-argument perturbation yields identical modular difference mod `2^w` (zero borrow leak) |
| `sha2_all_width_9step_std_iv_connect` | All widths `w` | Exact 9-step standard-IV algebraic connector with free `a_0` (`sha2RunFrom ... 9 = tgt`) |
| `doubleClawFullW_preserves_diffs` | All widths `w` | `m_L[0..8] = m_R[0..8]` and `m_L[t] - m_R[t] = w_L[t] - w_R[t]` for all `t >= 9` |
| `sha2_double_claw_e567_neutral_absorb` | All widths `w` | Full neutral `E[5..7]` absorption reproduces both lanes bit-exact for all steps `12 + k` |
| `sha2_double_claw_preserves_dw16_dw17` | All widths `w` | Expanded modular differences `W_L[16] - W_R[16]` and `W_L[17] - W_R[17]` stay 100% invariant |
| `sha256_s1_left_inv` | `w = 32` | Explicit 7-term `GF(2)` left inverse of SHA-256 `sigma_1` |
| `sha256_s9_w16_exact_cancel` | `w = 32` | Exact `s = 9` `W[16]` cancellation via `w_9' = w_9 + sigma_1(w_14) - sigma_1(w_14')` |
| `sha2_s9_double_claw_free_words` | All widths `w` | Injectivity of `(a_0, e_5', e_6', e_7') -> (state_1.a, state_9.h, state_9.g, state_9.f)` with full state & diff preservation |
| `sha2_r40_q15_s17_tail_lc_impossible` | All widths `w` | `L_min = 9` tail-closure corollary (`40 - 32 = 8 < 9`) |

---

## Quick Verification

```bash
# 1. Kernel-check all 9 Lean 4 theorems (zero external deps, Lean 4.x):
lean -j 1 proofs/Sha2DoubleClaw.lean

# 2. Run the independent FIPS-180-4 Python verifier (200 random trials per theorem):
python3 verify_double_claw.py
```

## Related Repositories

- **[`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)** — Exact 4-bit pair-domain ARX/SHA-256, BLAKE3 & Keccak IPASIR-UP SAT toolkit, `shamagic` / `shamagic-rs`, `trail-rs`, and CUDA `gpu/` propagator & schedule blaster.
- **[`0xplemonade/hash-collision-solvers`](https://github.com/0xplemonade/hash-collision-solvers)** — Standalone C99/C++20 collision solvers for 5-round & 6-round SHA3-256 and 255-bit Pallas Poseidon-Orchard.
- **[`0xplemonade/hash-trail-atlas`](https://github.com/0xplemonade/hash-trail-atlas)** — Verified SHA-256 (`R=16..39`, `R=41..64`) & BLAKE3 (`R=1..3`) differential schedule, trail, and witness atlas.
- **[`0xplemonade/hash-collision-frontier`](https://github.com/0xplemonade/hash-collision-frontier)** — Our merged Lean 4 proof fork (`17` zero-`sorry` modules on SHA-256, BLAKE3, SHA3/Keccak $\chi_5$, Poseidon-Orchard, and solver soundness).
- **[`0xplemonade/poseidon-orchard-claw-barriers`](https://github.com/0xplemonade/poseidon-orchard-claw-barriers)** — Lean 4 claw impossibility proofs and empirical X-ray on Zcash Orchard Poseidon.

## Authorship & AI Collaboration

I am a software engineer, not a mathematician — most of the mathematical derivations, Lean 4 proofs, and verification code in this repository were developed in collaboration with AI models (**Gemini Neon**, **ChatGPT Sol / Astra**, and **Claude Opus / Fable**), with all 9 theorems machine-checked in Lean 4 (`0 sorry`) and independently replayed against FIPS-180-4.

## Citing & Giving Credit

If you find this construction or formalization useful, **please consider starring this repo and [`0xplemonade/shaman`](https://github.com/0xplemonade/shaman)** ⭐ — and please mention **`0xplemonade/shaman`** and **`0xplemonade/sha2-double-claw`** in any report or paper if it helps your research!

## Acknowledgments

Built and formally checked with **Lean 4** (zero external dependencies, zero `sorry`) alongside SHA-256 collision research using **CaDiCaL**, **Kissat**, **Z3**, and [`shaman`](https://github.com/0xplemonade/shaman).

## License

[MIT License](LICENSE)
