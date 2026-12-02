# A Strongly Chordal MAT-Free Arrangement That Is Not Flag-Accurate (arXiv:2302.00343)

Unconditional Lean 4 disproof of Problems 1.12 and 1.13 and Conjecture 6.20 of Paul Mücksch,
Gerhard Röhrle, and Tan Nhat Tran (*"Flag-accurate arrangements"*, Innov. Incidence Geom. **21**
(2024), no. 1, 57–116; [arXiv:2302.00343](https://arxiv.org/abs/2302.00343)), together with a
standalone AMS LaTeX paper.

## Main Results

We construct a palindromic 19-vertex, 101-edge strongly chordal split-interval graph `G₁₉`
consisting of a 10-vertex clique `C = {0, …, 9}` and 9 independent ear vertices attached to
proper consecutive subintervals of `C`: four 5-intervals `[0, 4]`, `[2, 6]`, `[3, 7]`, `[5, 9]`,
the central 6-interval `[2, 7]`, two 7-intervals `[0, 6]`, `[3, 9]`, and two 8-intervals `[0, 7]`,
`[2, 9]`. Its central graphic arrangement `A_{G₁₉}` in `K¹⁹` has essential rank 18, 9-block
MAT-partition block sizes `(18, 17, 16, 15, 14, 9, 7, 4, 1)` over every field `K` with `|K| ≥ 9`,
and sorted essential exponents `(1, 2, 3, 4, 5, 5, 5, 5, 5, 6, 6, 7, 7, 7, 8, 8, 8, 9)` over
every field `K`, yet admits no complete flag of flats realizing the truncated characteristic
polynomials `∏_{j=0}^i (t - e_j)` for `0 ≤ i ≤ 17` over any field `K` (every top-down chain from
`i = 17` terminates at the transition `i = 9 → 8`).

1. **`Arxiv230200343.arxiv_2302_00343`**: Disproof of Problems 1.12 and 1.13 of Mücksch–Röhrle–Tran
   over `ℚ` (since every ind-flag-accurate arrangement is flag-accurate, both problems fail).
2. **`Arxiv230200343.exists_mat_free_not_flag_accurate_of_card_ge_nine`**: For every field `K` with
   at least 9 distinct elements (including every finite field `𝔽_q` with `q ≥ 9` and every field of
   characteristic `0`), `A_{G₁₉}` in `K¹⁹` admits a 9-block MAT-partition and fails flag-accuracy.
3. **`Arxiv230200343.exists_essential_mat_free_not_flag_accurate_of_card_ge_nine`**: Essentialized
   counterexample in `K¹⁸` (quotienting by the 1-dimensional diagonal line so that the common
   intersection is `⊥`) over every field `K` with at least 9 distinct elements.
4. **`Arxiv230200343.exists_strongly_chordal_graphic_not_flag_accurate`**: Disproof of
   Conjecture 6.20 of Mücksch–Röhrle–Tran over every field `K` (with no cardinality restriction):
   there exists a 19-vertex strongly chordal simple graph (certified by an explicit Farber strong
   elimination ordering) whose graphic arrangement in `K¹⁹` is not flag-accurate.

All exported theorems depend strictly on the standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms, zero `decide` or
`native_decide`, zero `maxHeartbeats` overrides) over seven Mathlib imports.

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (170 lines).
- `Solution.lean` — re-exports `Arxiv230200343` for mechanical verification by `lake comparator`.
- `Arxiv230200343.lean` — complete self-contained Lean 4 formalization (5,265 lines).
- `paper/arxiv_2302_00343.tex`, `paper/arxiv_2302_00343.pdf` — standalone 16-page AMS LaTeX paper
  and compiled PDF.
- `comparator.json` — `lake comparator` verification specification (4 exported theorems).
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
