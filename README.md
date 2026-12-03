# Almost All Finite Categories Are Monoids: Resolution of the Cruttwell--Leblanc Conjecture (OEIS A125696)

This repository contains a self-contained Lean 4 proof of the 2014 conjecture of G. Cruttwell and R. Leblanc, recorded in [OEIS A125696](https://oeis.org/A125696), that asymptotically almost all finite categories with $n$ morphisms are monoids (one-object categories, [OEIS A058129](https://oeis.org/A058129)), together with the companion 18-page AMS paper in [`paper/oeis_a125696.pdf`](paper/oeis_a125696.pdf) ([LaTeX source](paper/oeis_a125696.tex)).

## Main results

Let $c(n)$ (`OeisA125696.categoryCount`) and $m(n)$ (`OeisA125696.monoidCount`) denote the numbers of isomorphism classes of categories with $n$ morphisms and monoids of order $n$, and let $C(n)$ (`OeisA125696.labelledCategoryCount`) and $M(n)$ (`OeisA125696.labelledMonoidCount`) denote the corresponding labelled counts on `Fin n`. From a first-principles categorical Kleitman--Rothschild--Spencer upper bound $|\mathcal{T}(E, \mathrm{src}, \mathrm{tgt})| \le F(k)\exp(\tfrac{2}{5} k \log k)$ (where $k = |E^c|$ and $F(k) = \max(\{1\} \cup \{t^{(k - t)^2} : 1 \le t \le k\})$), we establish:

1. **Cruttwell--Leblanc conjecture / OEIS A125696** (`OeisA125696.oeis_a125696`): $\lim_{n \to \infty} m(n) / c(n) = 1$.
2. **Unlabelled multi-object super-exponential decay** (`OeisA125696.multiObject_ratio_superexp_decay`): $(c(n) - m(n)) / m(n) \le \exp(-\tfrac{2}{5} n \log n)$ for all sufficiently large $n$.
3. **Labelled multi-object super-exponential decay and dominance** (`OeisA125696.labelled_multiObject_ratio_superexp_decay`, `OeisA125696.labelled_monoid_proportion_tendsto_one`): $(C(n) - M(n)) / M(n) \le \exp(-\tfrac{7}{5} n \log n)$ for all sufficiently large $n$, and $\lim_{n \to \infty} M(n) / C(n) = 1$.

## Repository layout

- `OeisA125696.lean` (9,201 lines): Self-contained formalization (namespace `OeisA125696`, 7 public definitions/structures and 4 exported theorems) over 11 Mathlib imports, with zero `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (97 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution specification verifying all four exported theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/oeis_a125696.tex`, `paper/oeis_a125696.pdf`: Companion 18-page AMS mathematical paper aligned with `OeisA125696.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
