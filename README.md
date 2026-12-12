# Bilinear Motzkin–Straus Theorem & $K_{r+1}$-Free Spectral Spread

Companion MIT code, exact-$\mathbb{Q}$ certificates, and standalone pure-`Init` Lean 4.36.0 formalization for:

> **Lluis Eriksson**, *The Bilinear Motzkin–Straus Theorem, Indefinite Rank-2 Phase Transition, and Unconditional Global Complete-$r$-Partite Regimes for $K_{r+1}$-Free Spectral Spread*  
> AIRR.SCIENCE Record **`ARR-2026-3SWJNT5AWG8YCS2X` v1** (`ark:/77985/a1arr20263swjnt5awg8ycs2x.v1`)  
> https://airr.science/papers/ARR-2026-3SWJNT5AWG8YCS2X/

## Main Certified Results

1. **Exact All-$r$ Bilinear Motzkin–Straus Theorem (Theorem 1):**
   For every $K_{r+1}$-free graph $G$ (and every $K_{r+1}$-free graphon $W \in \mathcal{W}_r$) and all $p, q \ge 0$, there exists a complete $r$-partite graphon $W^* \in \mathcal{W}_r^{\mathrm{part}}$ with $\langle p, W q \rangle \le \langle p, W^* q \rangle \le PQ - \frac{1}{r}\bigl(\int \sqrt{pq}\bigr)^2$, proved via an exact universal neighborhood-averaging identity valid on every simple graph.
2. **Sharp Phase Transition at $\rho_c = 1$ (Theorem 2):**
   For every $r \ge 2$ and every $\rho > 1$, an explicit family on $K_{r-2} \vee C_5$ with $\max_i |g_i|/f_i = \rho$ strictly beats every $r$-partite subgraph.
3. **Unconditional Global Complete-$r$-Partite Regimes (Theorem 3):**
   $m_r(s) = m_r^{\mathrm{part}}(s)$ holds unconditionally over **all** $W \in \mathcal{W}_r$ on $[1 - 1/r^2, 1]$ for every $r \ge 3$ (purely analytic) and on $[s_{\mathrm{glob}}(r), 1]$ for $3 \le r \le 12$, starting at $s_{\mathrm{glob}}(3) = 37/50 = 0.740$ (certified continuously across $[s_{\mathrm{glob}}(r), 1 - 1/r^2]$ in 53 exact rational slices).
4. **Unconditional Global Upper Bounds on Unweighted $K_{r+1}$-Free Spectral Spread (Theorem 4):**
   Strict improvements over both $2/\sqrt{3} \approx 1.15470$ and naive Turán + Hou–Lu across all $3 \le r \le 11$, including:
   - $K_4$-free ($r = 3$): $\lambda_1(W) - \lambda_{\min}(W) \le 26971/25000 = 1.07884$ (closing **74.74%** of the gap to $S_{\mathrm{II}}(3) = \frac{6+4\sqrt{6}}{15} \approx 1.05320$);
   - $K_5$-free ($r = 4$): $\lambda_1(W) - \lambda_{\min}(W) \le 111611/100000 = 1.11611$ (closing **49.89%** of the gap to $S_{\mathrm{II}}(4) = \frac{3+2\sqrt{3}}{6} \approx 1.07735$).

## Repository Layout

- `verify/verify_zero_float.py` — AST-pure Python stdlib-only exact-$\mathbb{Q}$ verifier (`AST_AUDIT=(0,0,0)`, all 5 pillars + 6 adversarial negative controls).
- `verify/verify_mpmath_crosscheck.py` — Independent 50-digit `mpmath` numerical cross-validation.
- `data/c89_certificates.json` — Exact rational certificates for $r = 3 \dots 12$ and $C_5$ phase-transition witnesses.
- `src/generate_all_certificates.py` — Deterministic certificate generator.
- `tests/test_c89.py` — `pytest -W error` regression test suite (10 tests).
- `lean/BilinearMotzkinStraus.lean` & `lean/AuditAxioms.lean` — Standalone pure-`Init` Lean 4.36.0 formalization (zero Mathlib, `-DwarningAsError=true`, 10 audited theorems depending exclusively on `[propext, Quot.sound]`, zero `sorryAx`, zero `Classical.choice`, zero `native_decide`).

## Quick Reproduction

```bash
# 1. Exact-Q zero-float verification (Python stdlib only)
python3 verify/verify_zero_float.py

# 2. Full pytest suite
pytest -W error

# 3. Standalone pure-Init Lean 4.36.0 build & axiom audit
cd lean && lake build
```
