# Submission B: Computational verified partial results (DRAFT, not submitted)

- problem: 1206
- claim: PARTIAL
- name: Txena
- email (verdict only): iamtxena@gmail.com
- consent to publish verdict: yes
- URL: https://github.com/iamtxena/erdos-1206-partial (computational/)

## Body
**Large explicit cube-Sidon sets.** These verified sets go well beyond the site's existing N=191 data:

| N | |A| | |A|/N | Checked pairs a ≤ b | Duplicates | Witness file |
|---:|---:|---:|---:|---:|---|
| 10,000 | 6,776 | 0.677600 | 22,960,476 | 0 | `computational/witnesses/A10000_6776.txt.gz` |
| 100,000 | 60,481 | 0.604810 | 1,829,005,921 | 0 | `computational/witnesses/A100000_60481.txt.gz` |
| 1,000,000 | 542,826 | 0.542826 | 147,330,304,551 | 0 | `computational/witnesses/A1000000_542826.txt.gz` |
| 1,300,000 | 697,572 | 0.536594 | 243,303,696,378 | 0 | `computational/witnesses/A1300000_697572.txt.gz` |

Every set was checked by exact enumeration of all a≤b cube sums. The number of distinct pairs equals n(n+1)/2, and there are 0 duplicates. The densities decline slowly (density·√ln N ≈ 2.01–2.06). This is consistent with, but does not prove, a limit of 0.

**Block-coupling invariant G(h)=4f(h)−J(h).** Here f(h) is the maximum cube-Sidon subset of [1,h]. J(h) is the maximum total size of four cube-Sidon sets that together omit each element of [1,h] at least once, with every collision row covered by omission masks. We give exact values for all 1≤h≤206 with explicit masks, and G(h)>0 throughout. For 207≤h≤212, t=18 and G=(81,82,79,76,77,78). For 213..250 we give only verified upper-bound masks. All 250 masks were re-verified by an independent checker that recomputes every collision row from scratch.

**Crossing witness with G=0.** Take W={5,6,23,29,45,50,54,60,72,92,95,99,102} and Y={6842,8231,8249,9278}. The 52-site set W·Y has 33 collision rows, forms one connected component, needs a minimum hitting set of 14, and has f=38, so G=0. The scalar coupling therefore cannot be bounded below uniformly.

**Caveat.** The exhaustive "no" results at h=202/204/207/226/250 come from branch-and-bound searches. They are not RUP/DRAT-certified and are not claimed as certified.

**Verify.** Run `cd computational && sh verify_all.sh`.

## tools (≤400 chars)
Codex CLI (gpt-6.3-astra, xhigh) and Claude Code in an adversarial prover/reviewer loop generated proofs and code; all claims checked by Lean 4.37.1 (lake build, 0 sorry, #print axioms) and independent C++/Python verifiers. Human oversight: Txena.
