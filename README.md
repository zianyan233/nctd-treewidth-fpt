# Fixed-Parameter Algorithms for Non-Clashing Teaching on Bounded-Treewidth Incidence Graphs

Yuanhongde Wang · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)  
Preprint · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [MIT](LICENSE)

This preprint gives fixed-parameter algorithms for both positive and mixed non-clashing teaching, parameterized by the treewidth of the positive-incidence graph. It answers both treewidth questions for closed-neighborhood concepts posed in [Bhore, Khazaliya, and Mc Inerney, ICLR 2026, §5, p. 10](https://proceedings.iclr.cc/paper_files/paper/2026/file/b47c9f5cdfaad52e14f6d6fbb4553719-Paper-Conference.pdf#page=10) ([author version, §5](https://arxiv.org/pdf/2602.00657v2#page=15)). It also gives the mixed-case vertex-integrity and treedepth consequences. It does not solve the separate arbitrary-radius graph-ball, planar, or VC-dimension problems.

The paper uses a crown witness to cap the teaching budget, then replaces negative examples so that a bounded number of distinct broadcasts cross each tree-decomposition bag. A monadic second-order encoding completes the algorithms.

## Verification

```sh
python3 verification/exact.py
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean -j1 -DwarningAsError=true Audit.lean
```

The tested configuration is Lean 4.33.1 with the Mathlib revision pinned in `lean/lakefile.toml`. Five [axiom checks](verification/axioms.txt) cover witness extraction, injectivity and crown degrees, and the finite pairwise validity and budget for representative replacement. The Python tests are independent finite examples, including the different positive and mixed optima on (C_4). The Lean files do not formalize the decomposition, Ramsey, or MSO argument or the full algorithm. See [verification notes](verification/README.md).

AI assistance materially contributed to research, editing, and preparation of the verification artifacts. An independent AI-assisted mathematical review does not constitute external peer review. This work is a preprint, not a publication in ICLR.
