# Two-Dimensional Fiber-Profile Duality and Universal Subspace-Hitting Thresholds Beyond $11/(36 q^2)$

Machine-verified and zero-float verified proof companion for **Cycle 57** (by **Lluis Eriksson**, Östersund, Sweden).

## Summary of Proven Thresholds

For prime powers $q \ge 3$ and dimensions $d \ge 2$, define $\lambda^*_q(d, 1) := \limsup_{n \to \infty} \max_{A \subseteq \mathbb{F}_q^n} \mathbb{P}_{F \in \mathrm{Aff}_d(\mathbb{F}_q^n)}(|F \cap A| = 1)$. Combining Cycle 56's exact regime closures ($q \ge 7, d \ge 2$ and $(q,d) = (5,2)$) with **Two-Dimensional Fiber-Profile Duality**, **Exact Partition Duals**, **Quotient-Projection $L^1$ Stability**, and **45 Piecewise Cubic Bernstein-Secant Certificates**, all five remaining open regimes advance simultaneously:

| Regime | Prior Bound (Cycle 56) | Cycle 57 Bound | Normalized Drop $q^2(\frac{q-1}{q} - \lambda^*)$ | Asymptotic Benchmark $c_q(d,0)$ |
| :--- | :--- | :--- | :--- | :--- |
| $(3, 2)$ | $\frac{13}{21} = \frac{2}{3} - \frac{3}{7q^2}$ | **$\frac{89}{144} = \frac{2}{3} - \frac{7}{16q^2}$** | $0.43750$ | $\frac{16}{27} \approx 0.59259$ ($65.6\%$ gap closed) |
| $(3, d \ge 3)$ | $\frac{229}{360} = \frac{2}{3} - \frac{11}{40q^2}$ | **$\frac{179}{288} = \frac{2}{3} - \frac{13}{32q^2}$** | $0.40625$ ($+47.7\%$ jump) | $\frac{416}{729} \approx 0.57064$ ($47.0\%$ gap closed) |
| $(4, 2)$ | $\frac{563}{768} = \frac{3}{4} - \frac{13}{48q^2}$ | **$\frac{421}{576} = \frac{3}{4} - \frac{11}{36q^2}$** | $0.30556$ | $\frac{45}{64} = 0.703125$ ($40.7\%$ gap closed) |
| $(4, d \ge 3)$ | $\frac{303}{416} = \frac{3}{4} - \frac{9}{26q^2}$ | **$\frac{325}{448} = \frac{3}{4} - \frac{11}{28q^2}$** | $0.39286$ | $\frac{2835}{4096} \approx 0.69214$ ($42.4\%$ gap closed) |
| $(5, d \ge 3)$ | $\frac{769}{1000} = \frac{4}{5} - \frac{31}{40q^2}$ | **$\frac{267}{350} = \frac{4}{5} - \frac{13}{14q^2}$** | $0.92857$ | $\frac{11904}{15625} \approx 0.76186$ ($97.4\%$ gap closed) |

**Universal Corollaries:**
- For all $q \ge 3$ and $d \ge 2$: $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{11}{36 q^2}$.
- For all $q \ge 3$ and $d \ge 3$: $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{11}{28 q^2}$.
- For all $q \ge 5$ and $d \ge 3$: $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{13}{14 q^2}$.

## Verification Architecture & Reproducibility

1. **Dual Standalone Zero-Float Stdlib Python Suites (`verify_zero_float.py`, `verify_independent.py`)**
   - Execute completely standalone with zero cross-module imports, each self-audited via Python `ast` to guarantee zero `float` literals and zero `float(...)` calls (`int`, `Fraction`, `math.isqrt` / bisection only).
   - Both suites independently verify all 5 Quotient-Projection $L^1$ Stability branches (including adaptive Stepped-SoS, $S_3$-triad boxes, finite-$n$ `[c_lb, 1]` basin corners, and $1/q^2$ $c < d$ bounds), all finite-field spectra across `AG(2..8,3)`, `AG(2..6,4)`, and `AG(2,5)`, all 17 exhaustive 2D Fiber-Profile Dual B&B certificates (`max_x = K` unconstrained for $d_0=3$; `max_x in {3, 4}` for $d_0=2$), all 46 Partition Duals, all 45 Bernstein-secant cubics, Subcase 2b tails, and universal bounds across all prime powers $q \in [3, 200]$.
   ```bash
   python3 verify_zero_float.py
   python3 verify_independent.py
   ```
2. **Zero-Dependency Lean 4 Formalization (`Lean4/`)**
   - Uses Lean `v4.31.0` core only (`0 sorry`, `0 warnings`, `0 Classical.choice`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`).
   - Kernel-verifies (`by decide`) all rational Euler tail bounds, all 5 Stability branch checks, `AG(2,3)`, `AG(2,4)` has-line, `AG(2,5) (k=5, m=3)` (`drop >= 47/195`), analytical multinomial `AG(5,4)`/`AG(6,4)`/`AG(8,3)` checks, all 46 Partition Duals, all 45 Bernstein-secant cubics, Subcase 2b tails, and exact $q \ge 7$ universal inequalities (`6/7` for $d=2$, `2346/2401` for $d \ge 3$), alongside four proved `Int` ring/indicator lemmas (`bernstein_cubic_basis_identity_int`, `cubic_tail_monotone_universal_int`, `basin_indicator_quadratic_ineq_int`, and `s3_triad_indicator_ineq_int`). `CertifiedSpectraAnd2DFiberTables` documents the high-leaf-count exhaustive spectra and 17 2D Fiber B&B searches verified outside Lean by both AST-audited zero-float Python suites.
   ```bash
   cd Lean4
   lake build
   lake env lean AuditAxioms.lean
   ```

## License

MIT License. Copyright (c) 2026 Lluis Eriksson (`editor@airr.science`).
