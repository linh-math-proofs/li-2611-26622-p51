# A Divergent-Series Counterexample to the Shrinking Pyjama Problem

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

In Section 5 of Quasipolynomial pyjamas (arXiv:2611.26622), Sida Li asked (Problem 5.1) whether for every sequence $(\varepsilon_n)_{n=1}^\infty$ of positive real numbers with $\sum_{n=1}^\infty \varepsilon_n = \infty$, there exists a finite set $\{\psi_1, \dots, \psi_N\}$ of unit-norm complex numbers whose rotated pyjama stripes $E_{\psi_n}(\varepsilon_n)$ cover $\mathbb{C}$. We answer this question in the negative by constructing a positive non-increasing sequence $(\varepsilon_n)_{n=1}^\infty$ with $\sum_{n=1}^\infty \varepsilon_n = \infty$ such that $\bigcup_{n=1}^N E_{\psi_n}(\varepsilon_n) \ne \mathbb{C}$ for every $N \ge 1$ and every choice of unit-norm directions $\psi_1, \dots, \psi_N \in \mathbb{C}$.

## Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
lake exe cache get
lake build
```

`Challenge.lean` states the problem; `Solution.lean` proves it with zero `sorry` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
