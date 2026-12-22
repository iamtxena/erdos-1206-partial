# Erdős Problem #1206: verified partial results

Author: **Txena**. Problem: https://www.erdosproblems.com/1206. Does {1³,…,N³} contain a Sidon set of size ≫ N? The problem is **still open**. This repository does **not** solve it.

**Headline result (for reviewers):** the headline theorem is `Cofactors.cubeSidon_upper_bound_256`, a kernel-checked Lean 4 proof that every cube-Sidon A ⊆ [1,N] satisfies |A| ≤ 0.924575667·N + 2²⁰ (from 12 primes and 256 disjoint collision rows), stated alongside the certified scalar-method barrier `PrefixTree.SplitBarrier.split_ceiling`; this explicit bound is **not** claimed to beat existing literature bounds — the contribution is the verified formalization, the exact reductions, and the scalar-potential barrier.

## Package A: Lean 4 library (`Erdos1206/`)
- Lean `leanprover/lean4:v4.37.1`, no Mathlib, 226 `.lean` files, 3,358 theorem/lemma declarations.
- **0 `sorry`, 0 custom `axiom`s.** The open conjecture is stated only as `def Erdos1206Conjecture : Prop`. It is not proved.
- Key theorems (all depend only on `propext`, `Classical.choice`, `Quot.sound`; see `verify_axioms.lean`):
  - `Cofactors.cubeSidon_upper_bound_256`: every cube-Sidon A ⊆ [1,N] has 10⁹|A| ≤ 924575667·N + 1048576·10⁹, so |A| ≤ 0.924575667·N + 2²⁰.
  - `erdos_1206_upto_1000`: the linear-size statement holds for all N ≤ 1000 (explicit certified sets).
  - `cubeSidon_window_omissions`: uniform linear loss in residue classes of windows (N, N+N/R].
  - `PrimeLinks.not_three`: in a primitive collision a³+b³=c³+d³, no modulus divides exactly three entries.
  - `PrefixTree.linear_iff`, `telescope`, `dyadic`: an exact reduction of the conjecture to a bounded-cost scale-coupling condition.
  - `GlobalDensity.vanishes_iff_pair_labels`: an equivalence with a pair-label forcing statement.
  - `PrefixTree.SplitBarrier.split_ceiling`, `SharpPotential.scalar/drift`, `MeshProfile.feasible_iff/compare`: a ceiling (≈0.6599) for the scalar-potential method.
  - `PrefixTree.PrimeEscape.certs_prime/esc_valid/esc_le`: 142 kernel-checked prime escape certificates.

Reproduce (one command):
```
lake build && lake env lean verify_axioms.lean && grep -rnw sorry Erdos1206 Erdos1206.lean | wc -l   # expect 0
```

## Package B: computational artifacts (`computational/`)
- `G_h.csv`: exact f(h), t(h), J(h), G(h)=4f(h)−J(h) for 1 ≤ h ≤ 206, with explicit omission masks. G(h) > 0 for every row.
- `G_h_207_250_b63.csv`: values for 207..212 (t=18) and **upper-bound brackets only** for 213..250.
- `r62_cross.py`: the explicit 52-site W·Y crossing witness (33 collision rows, connected, minimum hitting set 14, f=38, G=0).
- `witnesses/*.txt.gz`: cube-Sidon sets for N = 10⁴, 10⁵, 10⁶, 1.3·10⁶, checked by `b36_sidon.cpp` (exact enumeration of all a≤b pair sums).

Reproduce:
```
cd computational && sh verify_all.sh
```

## Honest scope
- Exhaustive "no solution" results at h = 202/204/207/226/250 are branch-and-bound searches. They are **not** RUP/DRAT-certified. Only the explicit masks (upper bounds) are independently checked here.
- Witness densities (≈0.537 at N=1.3M) are empirical. They imply nothing about the limit.
- AI tools: Codex CLI (gpt-6.3-astra, xhigh) and Claude Code in an adversarial prover/reviewer loop generated proofs and code; all claims checked by Lean 4.37.1 (lake build, 0 sorry, #print axioms) and independent C++/Python verifiers. Human oversight: Txena.
