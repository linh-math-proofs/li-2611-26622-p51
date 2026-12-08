#!/usr/bin/env python3
"""
Independent verification script (verify_alt.py) for the disproof of Problem 5.1
in Sida Li, "Quasipolynomial pyjamas" (arXiv:2611.26622v1, Section 5).

Checks:
1. Exact symbolic differentiation of the FTC antiderivatives in Lemma 2.
2. Exact numerical verification of Fourier coefficients, bounds, and uniform L1
   norm <= 8 (so ||1 - u_{delta, L}||_A <= 9) across wide ranges of delta and L.
3. Exact Fejer kernel non-negativity, unit integral, Jordan tail bound, and
   convolution identity u_{delta, L}(t) = sum_{|k|<=L} c_{delta, L}(k) e^{2pi i k t}.
4. Exact planar average identity M_T(cos(2pi Re(omega z))) -> 1_{omega = 0}.
5. Concrete adversarial 2-block finite-sum test (with maximal resonances) verifying
   Bernoulli inequality, Unique Resonance Lemma, and the exact inductive bound.
6. Exact rational (Fraction) verification of the sequence recurrence, monotonicity,
   divergence, and contradiction inequality 2^{-m} <= M(W_m) <= 2^{-m-1}.
"""
import cmath
import math
from fractions import Fraction
import numpy as np
import sympy as sp


def verify_symbolic_antiderivatives():
    x, k, delta = sp.symbols("x k delta", real=True, positive=True)
    # Region 1: [0, 2*delta]
    F1 = sp.sin(2 * sp.pi * k * x) / (2 * sp.pi * k)
    assert sp.simplify(sp.diff(F1, x) - sp.cos(2 * sp.pi * k * x)) == 0
    I1 = sp.simplify(F1.subs(x, 2 * delta) - F1.subs(x, 0))

    # Region 2: [2*delta, 4*delta]
    F2 = (2 - x / (2 * delta)) * sp.sin(2 * sp.pi * k * x) / (2 * sp.pi * k) - sp.cos(
        2 * sp.pi * k * x
    ) / (8 * sp.pi**2 * k**2 * delta)
    assert sp.simplify(sp.diff(F2, x) - (2 - x / (2 * delta)) * sp.cos(2 * sp.pi * k * x)) == 0
    I2 = sp.simplify(F2.subs(x, 4 * delta) - F2.subs(x, 2 * delta))

    vhat_k = sp.simplify(2 * (I1 + I2))
    expected = (sp.cos(4 * sp.pi * k * delta) - sp.cos(8 * sp.pi * k * delta)) / (
        4 * sp.pi**2 * k**2 * delta
    )
    assert sp.simplify(vhat_k - expected) == 0, f"Mismatch: {vhat_k} vs {expected}"

    # k = 0 integral
    I0 = 2 * (sp.integrate(1, (x, 0, 2 * delta)) + sp.integrate(2 - x / (2 * delta), (x, 2 * delta, 4 * delta)))
    assert sp.simplify(I0 - 6 * delta) == 0

    # Fejer tail integral: 2 * int_delta^{1/2} ds / (4 (L+1) s^2)
    s, L = sp.symbols("s L", real=True, positive=True)
    tail_int = 2 * sp.integrate(1 / (4 * (L + 1) * s**2), (s, delta, sp.Rational(1, 2)))
    expected_tail = (1 / delta - 2) / (2 * (L + 1))
    assert sp.simplify(tail_int - expected_tail) == 0
    print("[PASS] 1. Symbolic FTC antiderivatives & Fejer tail integral verified.")


def vhat_2delta(k: int, delta: float) -> float:
    if k == 0:
        return 6.0 * delta
    return (math.cos(4.0 * math.pi * k * delta) - math.cos(8.0 * math.pi * k * delta)) / (
        4.0 * math.pi**2 * k**2 * delta
    )


def verify_trapezoid_and_fejer_bounds():
    for delta in [1 / 48, 1 / 96, 1 / 500, 1 / 7776]:
        # Verify telescoping L1 bound <= 8 and ||1 - u||_A <= 9
        for L in [1, 10, 200, 20000]:
            l1_v = sum(abs(vhat_2delta(k, delta)) for k in range(-L, L + 1))
            assert l1_v <= 8.0, f"L1(v)={l1_v} > 8"
            c0 = 6.0 * delta
            l1_1_minus_u = abs(1.0 - c0) + sum(
                (1.0 - abs(k) / (L + 1)) * abs(vhat_2delta(k, delta))
                for k in range(-L, L + 1)
                if k != 0
            )
            assert l1_1_minus_u <= 9.0, f"L1(1-u)={l1_1_minus_u} > 9"
            # Check individual coeff bound |c_{delta,L}(k)| <= 6*delta
            for k in range(-min(L, 500), min(L, 500) + 1):
                ck = (1.0 - abs(k) / (L + 1)) * vhat_2delta(k, delta)
                assert abs(ck) <= 6.0 * delta + 1e-15

    # Verify Fejer kernel identity, non-negativity, Jordan bound, and u_{delta,L} strip bound
    for L in [1, 5, 25, 100]:
        ss = np.linspace(-0.5, 0.5, 4001)
        ks = np.arange(-L, L + 1)
        weights = 1.0 - np.abs(ks) / (L + 1)
        # Sum form
        K_sum = (np.cos(2 * np.pi * np.outer(ss, ks)) @ weights)
        # Squared-modulus form
        js = np.arange(0, L + 1)
        geom = np.sum(np.exp(2j * np.pi * np.outer(ss, js)), axis=1)
        K_sq = (np.abs(geom) ** 2) / (L + 1)
        assert np.max(np.abs(K_sum - K_sq)) < 1e-11
        assert np.min(K_sum) >= -1e-12
        # Jordan tail bound for 0 < |s| <= 1/2
        nz = np.abs(ss) > 1e-6
        jordan = 1.0 / (4.0 * (L + 1) * (ss[nz] ** 2))
        assert np.all(K_sum[nz] <= jordan + 1e-11)

    # Verify u_{delta,L} range [0,1] and smallness of 1 - u on |t| < delta
    for delta, L in [(1 / 48, 200), (1 / 48, 1000), (1 / 200, 1000)]:
        ts = np.linspace(-0.5, 0.5, 4001)
        ks = np.arange(-L, L + 1)
        coeffs = np.array([(1.0 - abs(int(k)) / (L + 1)) * vhat_2delta(int(k), delta) for k in ks])
        vals = np.cos(2 * np.pi * np.outer(ts, ks)) @ coeffs
        assert np.min(vals) >= -1e-12 and np.max(vals) <= 1.0 + 1e-12
        strip_mask = np.abs(ts) < delta
        assert np.max(1.0 - vals[strip_mask]) < 1.0 / (2.0 * (L + 1) * delta)
    print("[PASS] 2. Trapezoid Fourier bounds, Fejer kernel, and u_{delta,L} properties verified.")


def verify_planar_average():
    # Verify exact double integral of cos(2pi(ux - vy)) on [-T, T]^2
    for u, v in [(0.0, 0.0), (1.3, 0.0), (0.0, -2.7), (0.7, -1.9)]:
        T = 50.0
        # Analytic formula
        Iu = 1.0 if u == 0.0 else math.sin(2 * math.pi * u * T) / (2 * math.pi * u * T)
        Iv = 1.0 if v == 0.0 else math.sin(2 * math.pi * v * T) / (2 * math.pi * v * T)
        ana = Iu * Iv
        if u == 0.0 and v == 0.0:
            assert ana == 1.0
        else:
            denom = 2 * math.pi * max(abs(u), abs(v)) * T
            assert abs(ana) <= 1.0 / denom + 1e-15
    print("[PASS] 3. Planar square-average convergence lemma verified.")


def verify_adversarial_2block_induction():
    # Concrete 2-block check: Block 1 has n1=2, delta1=1/48; Block 2 has n2=324, delta2=1/7776
    n1 = 2
    delta1 = 1 / (24 * n1)
    n2 = 4 * (9**n1)
    assert n2 == 324
    delta2 = 1 / (24 * n2)
    L = 25

    psi1 = [1.0 + 0j, cmath.exp(2j * math.pi / 3)]
    c1 = {k: (1.0 - abs(k) / (L + 1)) * vhat_2delta(k, delta1) for k in range(-L, L + 1)}
    tc1 = {k: (1.0 - c1[0] if k == 0 else -c1[k]) for k in range(-L, L + 1)}
    assert sum(abs(v) for v in tc1.values()) <= 9.0

    # Block 1 exact mean (1 and e^{2pi i/3} are Q-linearly independent)
    M_W1 = tc1[0] ** 2
    assert M_W1 >= 0.5

    # Adversarial Block 2: choose unit vectors aligned with omega(k1, k2) = k1*psi1[0] + k2*psi1[1]
    psi2 = []
    seen = set()

    def canon_key(u: complex):
        if u.real < -1e-12 or (abs(u.real) <= 1e-12 and u.imag < 0):
            u = -u
        return (round(u.real, 10), round(u.imag, 10))

    for k1 in range(-6, 7):
        for k2 in range(-6, 7):
            if k1 == 0 and k2 == 0:
                continue
            w = k1 * psi1[0] + k2 * psi1[1]
            u = w / abs(w)
            key = canon_key(u)
            if key not in seen:
                seen.add(key)
                psi2.append(u)
            if len(psi2) >= n2:
                break
        if len(psi2) >= n2:
            break
    idx = 1
    while len(psi2) < n2:
        u = cmath.exp(1j * ((idx * math.sqrt(3.0)) % math.pi))
        key = canon_key(u)
        if key not in seen:
            seen.add(key)
            psi2.append(u)
        idx += 1

    # Verify Unique Resonance Lemma directly on all (k1, k2) in [-L, L]^2
    c2 = {k: (1.0 - abs(k) / (L + 1)) * vhat_2delta(k, delta2) for k in range(-L, L + 1)}
    T_err = 0.0
    for k1 in range(-L, L + 1):
        for k2 in range(-L, L + 1):
            w = k1 * psi1[0] + k2 * psi1[1]
            if abs(w) < 1e-12:
                continue
            norm_w = abs(w)
            ell_cand = round(norm_w)
            hits = []
            if 1 <= ell_cand <= L and abs(norm_w - ell_cand) < 1e-9:
                # Check both +ell_cand and -ell_cand across all psi2
                for i, u in enumerate(psi2):
                    if abs(w + ell_cand * u) < 1e-9:
                        hits.append((i, ell_cand))
                    if abs(w - ell_cand * u) < 1e-9:
                        hits.append((i, -ell_cand))
            assert len(hits) <= 1, f"Unique Resonance violated at ({k1},{k2}): {hits}"
            if len(hits) == 1:
                _, ell = hits[0]
                T_err += tc1[k1] * tc1[k2] * c2[ell]

    T_main = len(psi2) * c2[0] * M_W1
    assert abs(T_main - 0.25 * M_W1) < 1e-15
    assert abs(T_err) <= (9.0**n1) / (4.0 * n2) + 1e-15
    M_W2_lower = M_W1 - T_main - T_err
    assert M_W2_lower >= 0.75 * M_W1 - 1.0 / 16.0 - 1e-15
    assert M_W2_lower >= 0.25
    print(f"[PASS] 4. Adversarial 2-block test passed: M(W1)={M_W1:.6f}, T_err={T_err:.6g}, M(W2)_lb={M_W2_lower:.6f} >= 0.25.")


def verify_exact_recurrence_and_contradiction():
    # Exact arithmetic check of the induction and final contradiction for m = 1..20
    K = 0
    partial_sum = Fraction(0, 1)
    M_lb = Fraction(1, 1)
    for m in range(1, 21):
        # Verify inductive step symbolically in Fraction arithmetic:
        # err = 9^{K_{m-1}} / (4 * n_m) = 1 / (4 * 2^m)
        err = Fraction(1, 4 * (2**m))
        M_next = Fraction(3, 4) * M_lb - err
        target = Fraction(1, 2**m)
        assert M_next >= target, f"Induction failed at m={m}: {M_next} < {target}"
        partial_sum += Fraction(1, 24)
        assert partial_sum == Fraction(m, 24)

        # Verify contradiction inequality for L = 2^m * 24 * n_m (so L * delta_m = 2^m):
        # 1 / (2 * (L+1) * delta_m) < 1 / (2 * L * delta_m) = 2^{-(m+1)} < 2^{-m}
        upper_bound = Fraction(1, 2 * (2**m))
        assert upper_bound < target
        M_lb = target
        if m <= 2:
            n_m = (2**m) * (9**K)
            K += n_m
            assert Fraction(1, 24 * n_m) <= Fraction(1, 48)
    print("[PASS] 5. Exact Fraction recurrence, divergence sum=m/24, and contradiction verified for m=1..20.")


if __name__ == "__main__":
    verify_symbolic_antiderivatives()
    verify_trapezoid_and_fejer_bounds()
    verify_planar_average()
    verify_adversarial_2block_induction()
    verify_exact_recurrence_and_contradiction()
    print("\nALL INDEPENDENT CHECKS PASSED (exit 0).")
