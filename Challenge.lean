module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace Arxiv230200343

/-- A linear subspace of `Kⁿ`, viewed as a candidate flat of a central arrangement. -/
abbrev Flat (K : Type) [Field K] (n : ℕ) := Submodule K (Fin n → K)

/-- A finite central arrangement of subspaces in `Kⁿ`. -/
abbrev Arrangement (K : Type) [Field K] (n : ℕ) := Finset (Flat K n)

/-- The common intersection `⋂_{H ∈ A} H` of a finite arrangement `A` (equal to `⊤` if `A = ∅`). -/
def intersection {K : Type} [Field K] {n : ℕ} (A : Arrangement K n) : Flat K n :=
  A.inf id

/-- The restriction `A^X = {X ∩ H | H ∈ A, X ⊈ H}` of an arrangement `A` to a flat `X`. -/
noncomputable def restrict {K : Type} [Field K] {n : ℕ}
    (A : Arrangement K n) (X : Flat K n) : Arrangement K n := by
  classical
  exact (A.filter fun H => ¬ X ≤ H).image (fun H => X ⊓ H)

/-- The union `⋃_{j < i} blocks j` of the blocks strictly preceding `i`. -/
noncomputable def earlier {K : Type} [Field K] {n m : ℕ}
    (blocks : Fin m → Arrangement K n) (i : Fin m) : Arrangement K n := by
  classical
  exact (Finset.univ.filter fun j => j < i).biUnion blocks

/-- An ordered partition `blocks : Fin m → Arrangement K n` of `A` is an *MAT-partition*
(Cuntz and Mücksch 2020; Mücksch, Röhrle, and Tran 2024, Definition 2.12) if its blocks are
nonempty, pairwise disjoint, and cover `A`, and every block `blocks i` satisfies:
1. `codim(⋂ blocks i) = |blocks i|` (independence),
2. `⋂ blocks i` is not contained in `⋃_{H ∈ earlier blocks i} H` (non-containment), and
3. `|earlier blocks i| - |(earlier blocks i)^H| = i` for every `H ∈ blocks i` (multiplicity). -/
def IsMATPartition {K : Type} [Field K] {n : ℕ} (A : Arrangement K n) {m : ℕ}
    (blocks : Fin m → Arrangement K n) : Prop :=
  (∀ i, (blocks i).Nonempty) ∧
  (∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)) ∧
  (∀ H, H ∈ A ↔ ∃ i, H ∈ blocks i) ∧
  ∀ i,
    n - Module.finrank K (intersection (blocks i)) = (blocks i).card ∧
    (∃ x ∈ intersection (blocks i), ∀ H ∈ earlier blocks i, x ∉ H) ∧
    ∀ H ∈ blocks i, (earlier blocks i).card = (restrict (earlier blocks i) H).card + i.val

/-- Whitney's subset expansion of the characteristic polynomial of the essentialized restriction
of `A` to `X`, measuring dimensions modulo `intersection A`. -/
noncomputable def characteristic {K : Type} [Field K] {n : ℕ}
    (A : Arrangement K n) (X : Flat K n) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (restrict A X).powerset,
    let Y : Flat K n := X ⊓ intersection S
    Polynomial.monomial
      (Module.finrank K Y - Module.finrank K (intersection A))
      ((-1 : ℤ) ^ S.card)

/-- The `index`-th dual MAT exponent `|{j | rank - index ≤ |blocks j|}|` (in `0`-based
nondecreasing order; Mücksch, Röhrle, and Tran 2024, Remark 2.13(ii)). -/
noncomputable def matExponent {K : Type} [Field K] {n m : ℕ}
    (blocks : Fin m → Arrangement K n) (rank index : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => rank - index ≤ (blocks j).card).card

/-- The graphic arrangement `𝒜_G = {ker(x_a - x_b) | G.Adj a b}` in `Kⁿ` associated to a simple
graph `G` on `Fin n` (Mücksch, Röhrle, and Tran 2024, Definition 6.1). -/
noncomputable def graphicArrangement (K : Type) [Field K] {n : ℕ}
    (G : SimpleGraph (Fin n)) : Arrangement K n := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2).image
    fun p : Fin n × Fin n =>
      { carrier := {x | x p.1 = x p.2}
        add_mem' := fun {a b} (hx : a p.1 = a p.2) (hy : b p.1 = b p.2) =>
          congrArg₂ (· + ·) hx hy
        zero_mem' := rfl
        smul_mem' := fun c {a} (hx : a p.1 = a p.2) => congrArg (c * ·) hx }

/-- A finite simple graph `G` on `Fin n` is *strongly chordal* if its vertices admit a strong
elimination ordering in the sense of Farber (1983, Section 4): an enumeration `σ : Fin n ≃ Fin n`
such that whenever `i ≤ j ≤ k` and `i ≤ l`, if `σ j` and `σ k` lie in the closed neighborhood of
`σ i` and `σ l` lies in the closed neighborhood of `σ j`, then `σ l` lies in the closed
neighborhood of `σ k`. -/
def IsStronglyChordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ σ : Fin n ≃ Fin n, ∀ i j k l : Fin n, i ≤ j → j ≤ k → i ≤ l →
    (σ i = σ j ∨ G.Adj (σ i) (σ j)) →
    (σ i = σ k ∨ G.Adj (σ i) (σ k)) →
    (σ j = σ l ∨ G.Adj (σ j) (σ l)) →
    (σ k = σ l ∨ G.Adj (σ k) (σ l))

/-- An arrangement `A` in `Kⁿ` of essential rank `rank = n - finrank(⋂ A)` is *flag-accurate*
(in the characteristic-polynomial formulation equivalent via Terao's factorization theorem and
Abe's division theorem to Mücksch, Röhrle, and Tran 2024, Definition 1.1(v)) if there exist a
nondecreasing exponent tuple `e : Fin rank → ℕ` and a monotone complete flag of flats `flag` in
the intersection lattice of `A` such that each `flag i` has dimension `i + 1` modulo `⋂ A` and
`characteristic A (flag i) = ∏_{j ≤ i} (X - e_j)`. -/
def IsFlagAccurate {K : Type} [Field K] {n : ℕ} (A : Arrangement K n) : Prop :=
  let rank := n - Module.finrank K (intersection A)
  ∃ e : Fin rank → ℕ, Monotone e ∧
    ∃ flag : Fin rank → Flat K n, Monotone flag ∧
      ∀ i, (∃ B ⊆ A, intersection B = flag i) ∧
        Module.finrank K (flag i) - Module.finrank K (intersection A) = i.val + 1 ∧
        characteristic A (flag i) =
          ∏ j ∈ Finset.range (i.val + 1),
            (Polynomial.X - Polynomial.C (if h : j < rank then (e ⟨j, h⟩ : ℤ) else 0))

/-- Over every field `K` of cardinality at least `9` (i.e., admitting an injection `Fin 9 → K`),
the rank-`18` graphic arrangement `𝒜(G₁₉)` in `K¹⁹` admits a `9`-block MAT-partition yet has no
monotone complete flag of flats realizing the sorted MAT exponent prefixes. -/
theorem exists_mat_free_not_flag_accurate_of_card_ge_nine (K : Type) [Field K]
    (hK : ∃ ι : Fin 9 → K, Function.Injective ι) :
    ∃ (A : Arrangement K 19) (blocks : Fin 9 → Arrangement K 19),
      (∀ H ∈ A, Module.finrank K H + 1 = 19) ∧
      IsMATPartition A blocks ∧
      ¬ (let rank := 19 - Module.finrank K (intersection A)
        ∃ flag : Fin rank → Flat K 19, Monotone flag ∧
          ∀ i, (∃ B ⊆ A, intersection B = flag i) ∧
            Module.finrank K (flag i) - Module.finrank K (intersection A) = i.val + 1 ∧
            characteristic A (flag i) =
              ∏ j ∈ Finset.range (i.val + 1),
                (Polynomial.X - Polynomial.C (matExponent blocks rank j : ℤ))) := by
  sorry

/-- Essential strengthening in `K¹⁸`: over every field `K` admitting an injection `Fin 9 → K`,
there exists an essential (`intersection A = ⊥`) rank-`18` hyperplane arrangement in `K¹⁸` with a
`9`-block MAT-partition that is not flag-accurate. -/
theorem exists_essential_mat_free_not_flag_accurate_of_card_ge_nine (K : Type) [Field K]
    (hK : ∃ ι : Fin 9 → K, Function.Injective ι) :
    ∃ (A : Arrangement K 18) (blocks : Fin 9 → Arrangement K 18),
      (∀ H ∈ A, Module.finrank K H + 1 = 18) ∧
      intersection A = ⊥ ∧
      IsMATPartition A blocks ∧
      ¬ (let rank := 18 - Module.finrank K (intersection A)
        ∃ flag : Fin rank → Flat K 18, Monotone flag ∧
          ∀ i, (∃ B ⊆ A, intersection B = flag i) ∧
            Module.finrank K (flag i) - Module.finrank K (intersection A) = i.val + 1 ∧
            characteristic A (flag i) =
              ∏ j ∈ Finset.range (i.val + 1),
                (Polynomial.X - Polynomial.C (matExponent blocks rank j : ℤ))) := by
  sorry

/-- Disproof of Problem 1.12 (and consequently Problem 1.13) of Mücksch, Röhrle, and Tran
(`arXiv:2302.00343`, *Innov. Incidence Geom.* **21** (2024), 57–116): not every MAT-free
hyperplane arrangement is flag-accurate. -/
theorem arxiv_2302_00343 :
    ¬ (∀ (K : Type) [Field K], ∀ n (A : Arrangement K n),
      (∀ H ∈ A, Module.finrank K H + 1 = n) →
      ∀ m (blocks : Fin m → Arrangement K n), IsMATPartition A blocks →
        let rank := n - Module.finrank K (intersection A)
        ∃ flag : Fin rank → Flat K n, Monotone flag ∧
          ∀ i, (∃ B ⊆ A, intersection B = flag i) ∧
            Module.finrank K (flag i) - Module.finrank K (intersection A) = i.val + 1 ∧
            characteristic A (flag i) =
              ∏ j ∈ Finset.range (i.val + 1),
                (Polynomial.X - Polynomial.C (matExponent blocks rank j : ℤ))) := by
  sorry

/-- Disproof of Conjecture 6.20 of Mücksch, Röhrle, and Tran (`arXiv:2302.00343`,
*Innov. Incidence Geom.* **21** (2024), 57–116) over *every* field `K` (including all finite
fields): there exists a `19`-vertex strongly chordal simple graph whose graphic arrangement in
`K¹⁹` is not flag-accurate. -/
theorem exists_strongly_chordal_graphic_not_flag_accurate (K : Type) [Field K] :
    ∃ G : SimpleGraph (Fin 19),
      IsStronglyChordal G ∧ ¬ IsFlagAccurate (graphicArrangement K G) := by
  sorry

end Arxiv230200343

end
