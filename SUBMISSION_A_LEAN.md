# Submission A: Lean 4 formal partial results (DRAFT, not submitted)

- problem: 1206
- claim: PARTIAL
- name: Txena
- email (verdict only): iamtxena@gmail.com
- consent to publish verdict: yes
- URL: https://github.com/iamtxena/erdos-1206-partial (to be made public after approval)

## Body
**Problem.** Does {1³,…,N³} contain a Sidon set of size ≫ N? Known results: Gabdullin–Konyagin (2024) show that cubes of the last ≈c·N^{1/2} integers below N are Sidon. Garaev–Garayev–Konyagin (2026) improve this to N^{4/7−o(1)} for infinitely many N. The question remains open.

**What we prove in Lean 4 (v4.37.1, no Mathlib, 3,358 theorems, 0 sorry, 0 custom axioms):**
1. *Explicit upper density.* Every cube-Sidon A ⊆ [1,N] satisfies |A| ≤ 0.924575667·N + 2²⁰ (`Cofactors.cubeSidon_upper_bound_256`). Twelve primes and 256 disjoint collision rows give the bound.
2. *Small N.* The linear-size statement holds for all N ≤ 1000 with explicit kernel-checked sets (`erdos_1206_upto_1000`).
3. *Structure.* Uniform linear loss in residue windows (`cubeSidon_window_omissions`). No modulus divides exactly three entries of a primitive collision (`PrimeLinks.not_three`).
4. *Exact reduction.* The conjecture is equivalent to a bounded-cost condition on coupling dyadic scales (`PrefixTree.linear_iff`, `telescope`, `dyadic`), and also to a pair-label forcing statement (`GlobalDensity.vanishes_iff_pair_labels`).
5. *Method barrier.* A certified ceiling Γ≈0.6599 for scalar drift potentials (`SplitBarrier.split_ceiling`, `SharpPotential`, `MeshProfile`). Any proof of f(N)=o(N) along this route needs a non-scalar argument.
6. *142 prime escape certificates*, kernel-checked (`PrimeEscape.certs_prime/esc_valid/esc_le`).

**Verify.** Run `lake build && lake env lean verify_axioms.lean`. Each listed theorem depends only on propext, Classical.choice and Quot.sound. The conjecture itself appears only as a Prop definition (`Erdos1206Conjecture`). It is not claimed.

## tools (≤400 chars)
Codex CLI (gpt-6.3-astra, xhigh) and Claude Code in an adversarial prover/reviewer loop generated proofs and code; all claims checked by Lean 4.37.1 (lake build, 0 sorry, #print axioms) and independent C++/Python verifiers. Human oversight: Txena.
