# Quantitative Response of Invariant Circles — Complete Three-Paper Edition

Complete three-paper archive (*Sharp Taylor Remainders*, *Optimal Fourier Recovery*, and *Paired Jumps, Leading Constants, and Earlier Resonances*) for the generalized standard map $y' = y + F(x)$, $x' = x + y' \pmod 1$ on weighted Wiener balls $A^r$, dated **25 December 2026** (`v1.0.0`).

- **Start here (combined 116-page bookmarked PDF)**: [KAM-reading.pdf](KAM-reading.pdf)
- **Chinese overview & reading guide**: [README.zh.md](README.zh.md)
- **Unified bibliography**: [references.bib](references.bib) (22 external references + 2 companion citations)
- **Verification guide**: [verification/README.zh.md](verification/README.zh.md)

## Papers Included

| Paper | Edition | English Preprint | Chinese Proof Guide | Scope & Literature |
| --- | --- | --- | --- | --- |
| **I. Sharp Taylor remainders for invariant circles of the generalized standard map** | v3 | [I/response.pdf](I/response.pdf) (16 pp.) | [I/guide-zh.pdf](I/guide-zh.pdf) (8 pp.) | [I/review/scope-zh.md](I/review/scope-zh.md) |
| **II. Optimal recovery of invariant circles from finitely many Fourier coefficients of the force** | v3 | [II/recovery.pdf](II/recovery.pdf) (20 pp.) | [II/guide-zh.pdf](II/guide-zh.pdf) (10 pp.) | [II/review/scope-zh.md](II/review/scope-zh.md) |
| **III. How earlier resonances affect the recovery of an invariant circle** | v1 | [III/resonances.pdf](III/resonances.pdf) (44 pp.) | [III/guide-zh.pdf](III/guide-zh.pdf) (17 pp.) | [III/review/scope-zh.md](III/review/scope-zh.md) |

Individual standalone snapshots of Papers I and II are also archived at [kam-sharp-taylor-remainders](https://github.com/phainon-commits/kam-sharp-taylor-remainders) and [kam-optimal-fourier-recovery](https://github.com/phainon-commits/kam-optimal-fourier-recovery); this repository contains the complete, cross-checked, manifest-sealed three-paper edition (`I v3`, `II v3`, `III v1`).

## One-Command Independent Verification (Python 3.10+ stdlib only)

```bash
python3 -B verification/contents.py
python3 -B verification/reproduce.py
```

- `verification/contents.py` checks all file SHA-256 digests against [MANIFEST.json](MANIFEST.json), all three edition manifests, all six individual PDFs and `KAM-reading.pdf`, all LaTeX labels/references/citations, `references.bib`, 82 local Markdown links, and four negative reference controls.
- `verification/reproduce.py` executes **8/8 finite verification groups** across Papers I, II, and III (including exact rational identities, Newton step diagnostics, fixed-residue checks, discrete Poisson bounds, alternating-phase history checks, the rigorous rational enclosure $1.0562731440295 < \mathcal{K}/\varphi^4 < 1.0563687475419$ with 305 edges and 30 positive pivots, and transition thresholds).

Both commands and fresh `pdflatex` rebuilds of all three English manuscripts are run automatically in [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

## AI Assistance, Scope, and Status

AI systems assisted with mathematical development, independent audit passes, finite verification scripts, and manuscript drafting; the human maintainer (`phainon-commits`) initiated and directed the project, curated this release, and takes responsibility for the archive. Finite arithmetic and rational-certificate checks do **not** constitute a formal Lean 4 proof of the infinite-dimensional analytic theorems, and the manuscripts have not yet undergone external peer review.

See [CITATION.cff](CITATION.cff) for citation metadata.
