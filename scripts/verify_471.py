"""First-principles, pure-integer, -O-safe outward-interval verifier for Erdos #471 (Ulam seed).

Checks the combinatorial base through 40000 and selected arithmetic bounds in
paper/main.tex, including both printed Case B tables (read from that file).
Uses standard-library integer intervals and exact rationals. The analytic
arguments and the cited theorems are separate inputs.

  1. First-principles transcendental constants: Machin `pi`, rational `atan`, Euler-Mascheroni `gamma`.
  2. Direct seed and greedy distinct-triple base through 40000 (Sieve of Eratosthenes cross-checked
     against trial division: 4203 primes, 4 seeds + 4196 non-seed witnesses = 4200 accepted primes,
     384 unit classes mod 663, CRT multiplier 443, uniform D-endpoint bounds, and trial-division p = 40009).
  3. Direct Ramanujan sums `c_q(-N) = mu(q)` (exact divisor recurrence and outward-interval
     trigonometric evaluation) and signed singular-series coefficient extraction.
  4. Scale `x = 160/437 * N`, exact exponential endpoints `exp(20.914)` and `exp(41.828)`,
     scale-invariant support separation `0.01*x > 2Q`, weight energy `E`, exact product variance
     `V_v = 160367/3916800`, convolution lower bound, Fourier tail decay, and raw singular series.
  5. Exact Rodrigues `L^1`/`L^2`/`L^infty` interpolation bounds for `b_{0.12,16}` and `b_{0.30,24}`,
     second-derivative `L^1` norms (`10480`, `11280`, `347`, `210`), and Van der Corput constants (`29`, `48`).
  6. Critical-line zero-count slope (`2*atan(20/3) > 2.8438`), Platt-Trudgian dyadic prime mass,
     Parity-independent conductor heights through `400000`, uniform proper prime powers (`2.24*sqrt(x)`),
     sharp `q = 1` bounds (`|P_w - x*w_hat| < 10^-6*x`, `|P_v(0) - x| < 2e-7*x`), continuous Stieltjes
     low/high/trivial/residual-IBP zero budgets, and 28 exact high-zero cells.
  7. Full-circle `P_w` energy at height `T = 10^8`, exact 7069-pair sample of the
     arc-energy inequality and multiplicative sandwich, major-arc replacement (`< 0.027`), `1/E`-normalized
     Fourier tail debit at `|delta| > 16`, mid-arc `H`-cost (`< 0.018`), net main term (`> 2.101`),
     and dyadic restoration (`5.808 + 0.104j`, exact sum `722512/1000 = 722.512`, cost `< 0.015`).
  8. Elementary Chebyshev/factorial/harmonic checks (`m = 1, 2, 36, 888`), pointwise
     `|lambda_d| <= 1 + 0.61/2.80 < 1.22` (`d = 467197` witness), first-principles diagonalized
     divisor mean-square bounds (`<= 9.031 < 9.50` in Regime I, `<= 6.230 < 6.32` in Regime II near,
     `<= 7.270 < 7.50` in Regime II far), and Regime I/II small-`M` mean-square bounds.
  9. Parity-separated Regime I Type I bounds (exponent `10.228` for `W/Q_1 < 1/8`, all three first
     blocks, unscaled Case 2 central allowance, propagated into the sweep), exact `(b_0 - 1)/U`
     integral (`0.000218`) at `exp(41.828)` / `exp(20.914)`, consistent upper envelopes applied
     before (25), and 64-cell outward sweep (`M_I <= 2.00239 < 2.025`, mid-arc slack `> 0.0148`).
 10. Weighted energy ratios `C_{1/2}(z)` (including strict `D = 870870` minimizer separation among
     all 5 `omega(D) = 7` candidates and Case B with `K = 4 * 2^{omega(d) - 1}`) and `C_{2/5}(z')`
     (with `C_*(2/5) < 3.620 < 3.64`, directed `U_d <= W_d`, exact periodic discrepancy `B_d` on all
     8 classes `d | 210`, and exact `e^17` tail `0.369464 < 0.385`).
 11. Numerical bounds for Regime II for ALL `L >= 55.212` to infinity: derived Near Type I (21b)
     and Far Type I (21c) bounds, parameter-driven nonvacuous `h >= 1` decay checks, exact overlap
     exponent `6.692` at `L = 55.212`, Near Bilinear (`<= 0.109`), combined Near (`<= 0.111 < 0.122`),
     Far (`<= 0.01335 < 0.014`), and global `M_II <= 1.7884 < 2.025` (`<= 1.90592` under `0.122`).
 12. Final usable ternary weight margin (`> 0.073 * E * x^2 > 0.051 * x^2`).
 13. BMOR progression endpoints and Helfgott weighted and counting margins.
     python3 -O scripts/verify_471.py ends with FINITE_ONLY.
     Add --self-test for calibrated mutation tests ending with PLANTS_CAUGHT.
"""

import sys
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
from dataclasses import dataclass

S = 10**12
D_CUT = 4 * 10**18
R_MAJ = 200000
TWO_R = 400000
T_PLATT_TRUDGIAN = 3 * 10**12


# ---------------------------------------------------------------------------
# 0. Core -O-safe enforcement and exact integer outward-interval arithmetic
# ---------------------------------------------------------------------------

def need(cond, tag):
    if not cond:
        raise SystemExit("CHECK_FAILED: " + str(tag))


def up(a, b):
    need(b > 0 and a >= 0, ("up_domain", a, b))
    return (a + b - 1) // b


def iv_check(x, tag="iv_check"):
    need(
        isinstance(x, tuple)
        and len(x) == 2
        and isinstance(x[0], int)
        and isinstance(x[1], int)
        and 0 <= x[0] <= x[1],
        (tag, x),
    )


def iv_verify_rational(iv, a, b, tag="iv_verify_rational"):
    """Verify `iv` is a valid nonnegative outward bracket of exact rational a / b."""
    iv_check(iv, (tag, "invalid_iv"))
    need(isinstance(a, int) and isinstance(b, int) and a >= 0 and b > 0, (tag, "rat_dom", a, b))
    need(iv[0] * b <= a * S <= iv[1] * b, (tag, "not_outward", iv, a, b))


def iv_int(n):
    need(isinstance(n, int) and n >= 0, ("iv_int", n))
    return (n * S, n * S)


def iv_frac(a, b):
    need(a >= 0 and b > 0, ("iv_frac", a, b))
    iv = (a * S // b, up(a * S, b))
    iv_verify_rational(iv, a, b, "iv_frac_post")
    return iv


def iv_add(x, y):
    iv_check(x, "iv_add_x")
    iv_check(y, "iv_add_y")
    return (x[0] + y[0], x[1] + y[1])


def iv_sub(x, y):
    iv_check(x, "iv_sub_x")
    iv_check(y, "iv_sub_y")
    need(x[0] >= y[1], ("iv_sub_neg", x, y))
    return (x[0] - y[1], x[1] - y[0])


def iv_scale(x, k):
    iv_check(x, "iv_scale")
    need(isinstance(k, int) and k >= 0, ("iv_scale_k", k))
    return (x[0] * k, x[1] * k)


def iv_mul(x, y):
    iv_check(x, "iv_mul_x")
    iv_check(y, "iv_mul_y")
    return (x[0] * y[0] // S, up(x[1] * y[1], S))


def iv_div(x, y):
    iv_check(x, "iv_div_x")
    iv_check(y, "iv_div_y")
    need(y[0] > 0, ("iv_div_zero", y))
    return (x[0] * S // y[1], up(x[1] * S, y[0]))


def isqrt_lo(n):
    need(n >= 0, ("isqrt_neg", n))
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            need(x * x <= n < (x + 1) * (x + 1), ("isqrt_lo", n))
            return x
        x = y


def isqrt_hi(n):
    r = isqrt_lo(n)
    if r * r == n:
        return r
    need(r * r < n <= (r + 1) * (r + 1), ("isqrt_hi", n))
    return r + 1


def iv_sqrt(x):
    iv_check(x, "iv_sqrt")
    return (isqrt_lo(x[0] * S), isqrt_hi(x[1] * S))


def iv_pow_int(x, k):
    """Exact single-rounding outward bracket of x^k for nonnegative interval x and integer k >= 0."""
    iv_check(x, "iv_pow_int")
    need(isinstance(k, int) and k >= 0, ("iv_pow_k", k))
    if k == 0:
        return (S, S)
    if k == 1:
        return x
    denom = S ** (k - 1)
    return ((x[0] ** k) // denom, up(x[1] ** k, denom))


def iv_mul_pow_hi(factor_iv, base_iv, k):
    """Single-rounding upper bound on S * factor * base^k."""
    iv_check(factor_iv, "iv_mul_pow_factor")
    iv_check(base_iv, "iv_mul_pow_base")
    need(isinstance(k, int) and k >= 0, ("iv_mul_pow_k", k))
    return up(factor_iv[1] * (base_iv[1] ** k), S**k)


def iv_kth_root_int(n, k):
    """Outward bracket of S * n^(1/k) for integers n >= 0, k >= 1."""
    need(isinstance(n, int) and n >= 0 and isinstance(k, int) and k >= 1, ("kth_root_dom", n, k))
    if n == 0:
        return (0, 0)
    target = n * (S**k)
    lo = 0
    hi = 1 << ((target.bit_length() + k - 1) // k + 1)
    while hi**k < target:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**k <= target:
            lo = mid
        else:
            hi = mid
    if lo**k == target:
        hi = lo
    need(lo**k <= target <= hi**k and hi - lo <= 1, ("kth_root_post", n, k))
    return (lo, hi)


def iv_fifth_sq(a, b):
    """Outward bracket of S * (a / b)^(2/5) for integers a >= 0, b > 0."""
    need(a >= 0 and b > 0, ("fifth_sq", a, b))
    if a == 0:
        return (0, 0)
    target = (S**5) * a * a
    q = b * b
    lo = 0
    hi = S
    while (hi**5) * q < target:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if (mid**5) * q >= target:
            hi = mid
        else:
            lo = mid
    if (hi**5) * q == target:
        lo = hi
    need((lo**5) * q <= target <= (hi**5) * q and hi - lo <= 1, ("fifth_bracket", a, b))
    return (lo, hi)


def iv_fifth_sq_iv(x):
    iv_check(x, "fifth_sq_iv")
    return (iv_fifth_sq(x[0], S)[0], iv_fifth_sq(x[1], S)[1])


def iv_exp_pos(num, den):
    """Outward bracket of S * exp(num / den) for num >= 0, den > 0 via halving + Taylor."""
    need(num >= 0 and den > 0, ("exp_dom", num, den))
    if num == 0:
        return (S, S)
    k = 0
    d = den
    while num > d:
        d *= 2
        k += 1
    lo = 0
    hi = 0
    p_num = 1
    p_den = 1
    for j in range(36):
        lo += (p_num * S) // p_den
        hi += up(p_num * S, p_den)
        p_num *= num
        p_den *= (j + 1) * d
    hi += 2 * up(p_num * S, p_den)
    iv = (lo, hi)
    for _ in range(k):
        iv = iv_mul(iv, iv)
    return iv


def iv_exp_neg(num, den):
    """Outward bracket of S * exp(-num / den) for num >= 0, den > 0."""
    e = iv_exp_pos(num, den)
    return iv_div((S, S), e)


def iv_exp_pos_iv(x):
    iv_check(x, "exp_pos_iv")
    return (iv_exp_pos(x[0], S)[0], iv_exp_pos(x[1], S)[1])


def iv_exp_neg_iv(x):
    iv_check(x, "exp_neg_iv")
    return (iv_exp_neg(x[1], S)[0], iv_exp_neg(x[0], S)[1])


def iv_log_ratio(a, b):
    """Outward bracket of S * log(a / b) for 1 <= a / b <= 2."""
    need(0 < b <= a <= 2 * b, ("log_ratio_dom", a, b))
    c = a - b
    d = a + b
    lo = 0
    hi = 0
    p_num = c
    p_den = d
    for j in range(1, 48, 2):
        lo += (2 * p_num * S) // (j * p_den)
        hi += up(2 * p_num * S, j * p_den)
        p_num *= c * c
        p_den *= d * d
    hi += up(2 * p_num * d * d * S, 49 * p_den * (d * d - c * c))
    return (lo, hi)


def iv_log_int(n):
    need(n >= 1, ("log_int", n))
    k = n.bit_length() - 1
    l2 = iv_log_ratio(2, 1)
    rem = iv_log_ratio(n, 1 << k)
    return (k * l2[0] + rem[0], k * l2[1] + rem[1])


def iv_log_frac(a, b):
    """Outward bracket of S * log(a / b) for a >= b > 0."""
    need(a >= b > 0, ("log_frac", a, b))
    k = 0
    bb = b
    while a > 2 * bb:
        bb *= 2
        k += 1
    l2 = iv_log_ratio(2, 1)
    rem = iv_log_ratio(a, bb)
    return (k * l2[0] + rem[0], k * l2[1] + rem[1])


def iv_log_iv(x):
    """Outward bracket of S * log(x) for interval x >= 1."""
    iv_check(x, "log_iv")
    need(x[0] >= S, ("log_iv_lt1", x))
    return (iv_log_frac(x[0], S)[0], iv_log_frac(x[1], S)[1])


def iv_atan_small(a, b):
    """Outward bracket of S * atan(a / b) for 0 < a / b <= 1/2 via paired alternating series."""
    need(a > 0 and b >= 2 * a, ("atan_small_dom", a, b))
    lo = 0
    hi = 0
    p_num = a
    p_den = b
    a2 = a * a
    b2 = b * b
    a4 = a2 * a2
    b4 = b2 * b2
    j = 0
    while True:
        k1 = 4 * j + 1
        k2 = 4 * j + 3
        if p_num * S <= k1 * p_den:
            hi += 1
            break
        pair_num = p_num * (k2 * b2 - k1 * a2)
        pair_den = k1 * k2 * p_den * b2
        need(pair_num > 0 and pair_den > 0, ("atan_pair_sign", a, b, j))
        lo += (pair_num * S) // pair_den
        hi += up(pair_num * S, pair_den)
        p_num *= a4
        p_den *= b4
        j += 1
        need(j <= 40, ("atan_no_converge", a, b))
    iv_check((lo, hi), "atan_small_out")
    return (lo, hi)


def iv_pi():
    """First-principles outward bracket of S * pi via Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    a5 = iv_atan_small(1, 5)
    a239 = iv_atan_small(1, 239)
    pi_iv = iv_sub(iv_scale(a5, 16), iv_scale(a239, 4))
    need(
        pi_iv[0] * 10**9 > 3141592653 * S and pi_iv[1] * 10**9 < 3141592654 * S,
        ("pi_machin_sanity", pi_iv),
    )
    return pi_iv


def iv_atan_rat(a, b, pi_iv=None):
    """Outward bracket of S * atan(a / b) for arbitrary positive rationals a, b > 0."""
    need(a > 0 and b > 0, ("atan_rat_dom", a, b))
    if pi_iv is None:
        pi_iv = iv_pi()
    if 2 * a <= b:
        return iv_atan_small(a, b)
    if a == b:
        return iv_div(pi_iv, iv_int(4))
    if a < b:
        return iv_sub(iv_div(pi_iv, iv_int(4)), iv_atan_small(b - a, b + a))
    return iv_sub(iv_div(pi_iv, iv_int(2)), iv_atan_rat(b, a, pi_iv))


def iv_euler_gamma(n_terms=1000):
    """Outward bracket of S * gamma via H_n - log(n) - 1/(2n) < gamma < H_n - log(n) - 1/(2(n+1))."""
    need(n_terms >= 200, ("gamma_n_small", n_terms))
    h_lo = 0
    h_hi = 0
    for k in range(1, n_terms + 1):
        h_lo += S // k
        h_hi += up(S, k)
    ln_iv = iv_log_int(n_terms)
    g_lo = h_lo - ln_iv[1] - up(S, 2 * n_terms)
    g_hi = h_hi - ln_iv[0] - (S // (2 * (n_terms + 1)))
    iv_check((g_lo, g_hi), "euler_gamma")
    need(g_lo * 1000 > 577 * S and g_hi * 1000 < 578 * S, ("euler_gamma_range", g_lo, g_hi))
    return (g_lo, g_hi)


def _cos_sin_rat_unit(u_num, u_den):
    """Outward brackets (cos_iv, sin_iv) of S*cos(u), S*sin(u) for rational 0 <= u = u_num/u_den <= 1."""
    need(0 <= u_num <= u_den and u_den > 0, ("trig_unit_dom", u_num, u_den))
    if u_num == 0:
        return (S, S), (0, 0)
    u2_n = u_num * u_num
    u2_d = u_den * u_den
    u4_n = u2_n * u2_n
    u4_d = u2_d * u2_d

    c_lo = 0
    c_hi = 0
    p_n = 1
    p_d = 1
    fac = 1
    j = 0
    while True:
        if p_n * S <= fac * p_d:
            c_hi += 1
            break
        k1 = 4 * j + 1
        k2 = 4 * j + 2
        fac2 = fac * k1 * k2
        pair_n = p_n * (k1 * k2 * u2_d - u2_n)
        pair_d = fac2 * p_d * u2_d
        c_lo += (pair_n * S) // pair_d
        c_hi += up(pair_n * S, pair_d)
        p_n *= u4_n
        p_d *= u4_d
        fac = fac2 * (4 * j + 3) * (4 * j + 4)
        j += 1
        need(j <= 12, ("cos_no_converge", u_num, u_den))

    s_lo = 0
    s_hi = 0
    p_n = u_num
    p_d = u_den
    fac = 1
    j = 0
    while True:
        if p_n * S <= fac * p_d:
            s_hi += 1
            break
        k1 = 4 * j + 2
        k2 = 4 * j + 3
        fac2 = fac * k1 * k2
        pair_n = p_n * (k1 * k2 * u2_d - u2_n)
        pair_d = fac2 * p_d * u2_d
        s_lo += (pair_n * S) // pair_d
        s_hi += up(pair_n * S, pair_d)
        p_n *= u4_n
        p_d *= u4_d
        fac = fac2 * (4 * j + 4) * (4 * j + 5)
        j += 1
        need(j <= 12, ("sin_no_converge", u_num, u_den))

    iv_check((c_lo, c_hi), "cos_unit")
    iv_check((s_lo, s_hi), "sin_unit")
    return (c_lo, c_hi), (s_lo, s_hi)


def _neg_signed_iv(iv):
    return (-iv[1], -iv[0])


def iv_exp2pi_signed(r, q, pi_iv):
    """Signed outward brackets ((re_lo, re_hi), (im_lo, im_hi)) for S * exp(2*pi*i * r / q)."""
    need(q >= 1, ("exp2pi_q", q))
    r = r % q
    octant = (8 * r) // q
    rem = (8 * r) % q
    m = rem if (octant % 2 == 0) else (q - rem)
    den = 4 * q * S
    c_at_lo, s_at_lo = _cos_sin_rat_unit(pi_iv[0] * m, den)
    c_at_hi, s_at_hi = _cos_sin_rat_unit(pi_iv[1] * m, den)
    c_iv = (c_at_hi[0], c_at_lo[1])
    s_iv = (s_at_lo[0], s_at_hi[1])
    if octant == 0:
        return c_iv, s_iv
    if octant == 1:
        return s_iv, c_iv
    if octant == 2:
        return _neg_signed_iv(s_iv), c_iv
    if octant == 3:
        return _neg_signed_iv(c_iv), s_iv
    if octant == 4:
        return _neg_signed_iv(c_iv), _neg_signed_iv(s_iv)
    if octant == 5:
        return _neg_signed_iv(s_iv), _neg_signed_iv(c_iv)
    if octant == 6:
        return s_iv, _neg_signed_iv(c_iv)
    return c_iv, _neg_signed_iv(s_iv)


# ---------------------------------------------------------------------------
# 1. Elementary number-theoretic helpers
# ---------------------------------------------------------------------------

def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def is_prime_trial(n):
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_up_to(limit):
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    p = 2
    while p * p <= limit:
        if sieve[p]:
            for m in range(p * p, limit + 1, p):
                sieve[m] = False
        p += 1
    return [i for i in range(2, limit + 1) if sieve[i]]


def step_ulam(q_set, require_distinct=True):
    out = set(q_set)
    arr = sorted(q_set)
    n = len(arr)
    for i in range(n):
        j_start = i + 1 if require_distinct else i
        for j in range(j_start, n):
            k_start = j + 1 if require_distinct else j
            for k in range(k_start, n):
                s = arr[i] + arr[j] + arr[k]
                if is_prime_trial(s):
                    out.add(s)
    return out


def mu_val(n):
    m = 1
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            x //= d
            if x % d == 0:
                return 0
            m = -m
        d += 1
    if x > 1:
        m = -m
    return m


def phi_sieve(limit):
    phi = list(range(limit + 1))
    for i in range(2, limit + 1):
        if phi[i] == i:
            for j in range(i, limit + 1, i):
                phi[j] -= phi[j] // i
    return phi


def factorial(n):
    need(n >= 0, ("fact_neg", n))
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res


def ramanujan_recurrence_table(q_max, n_val):
    """Exact integer table of c_q(-n_val) for 1 <= q <= q_max from sum_{d|q} c_d(-N) = q * 1_{q|N}."""
    c_vals = [0] * (q_max + 1)
    for q in range(1, q_max + 1):
        rhs = q if (n_val % q == 0) else 0
        sub_sum = 0
        d = 1
        while d * d <= q:
            if q % d == 0:
                if d < q:
                    sub_sum += c_vals[d]
                q2 = q // d
                if q2 != d and q2 < q:
                    sub_sum += c_vals[q2]
            d += 1
        c_vals[q] = rhs - sub_sum
    return c_vals


# ---------------------------------------------------------------------------
# 2. Seed and base through D = 4*10^18
# ---------------------------------------------------------------------------

def verify_seed_and_base(
    seed=frozenset({3, 5, 7, 11}),
    base_limit=40000,
    d_cut=D_CUT,
    p_max=D_CUT,
    require_distinct=True,
    forbidden=frozenset({2, 13, 17}),
    rep_limit=19000,
):
    """Exact stage 0/1, sieve+trial-division base <= 40000 (4 seeds + 4196 witnesses), 384 classes mod 663."""
    q0 = set(seed)
    q1 = step_ulam(q0, require_distinct=require_distinct)
    need(q1.isdisjoint({2, 13, 17}), ("stage1_exclusions", sorted(q1 & {2, 13, 17})))
    need(q1 == {3, 5, 7, 11, 19, 23}, ("stage1", sorted(q1)))

    if require_distinct:
        ord13 = [
            (a, b, c) for a in q0 for b in q0 for c in q0
            if a != b and a != c and b != c and a + b + c == 13
        ]
        ord17 = [
            (a, b, c) for a in q0 for b in q0 for c in q0
            if a != b and a != c and b != c and a + b + c == 17
        ]
        ord19 = [
            (a, b, c) for a in q0 for b in q0 for c in q0
            if a != b and a != c and b != c and a + b + c == 19
        ]
        ord23 = [
            (a, b, c) for a in q0 for b in q0 for c in q0
            if a != b and a != c and b != c and a + b + c == 23
        ]
    else:
        ord13 = [(a, b, c) for a in q0 for b in q0 for c in q0 if a + b + c == 13]
        ord17 = [(a, b, c) for a in q0 for b in q0 for c in q0 if a + b + c == 17]
        ord19 = [(a, b, c) for a in q0 for b in q0 for c in q0 if a + b + c == 19]
        ord23 = [(a, b, c) for a in q0 for b in q0 for c in q0 if a + b + c == 23]
    need(len(ord13) == 0 and len(ord17) == 0, ("distinct_excludes_13_17", len(ord13), len(ord17)))
    need(len(ord19) == 6 and len(ord23) == 6, ("ordered_triples", len(ord19), len(ord23)))

    p_list = primes_up_to(base_limit)
    p_trial = [n for n in range(2, base_limit + 1) if is_prime_trial(n)]
    need(p_list == p_trial, "sieve_matches_trial_40000")
    need(len(p_list) == 4203, ("prime_count_40000", len(p_list)))

    accepted = set(q0)
    witness_count = 0
    for p in p_list:
        if p in accepted or p in forbidden:
            continue
        found = False
        for i in p_list:
            if i >= p // 3:
                break
            if i not in accepted:
                continue
            for j in p_list:
                if require_distinct and j <= i:
                    continue
                if not require_distinct and j < i:
                    continue
                k = p - i - j
                if require_distinct and k <= j:
                    break
                if not require_distinct and k < j:
                    break
                if j in accepted and k in accepted:
                    found = True
                    break
            if found:
                break
        need(found, ("base_triple_missing", p))
        accepted.add(p)
        witness_count += 1

    need(witness_count == 4196, ("witness_count_4196", witness_count))
    need(len(accepted) == 4200, ("accepted_count", len(accepted)))
    need(accepted.isdisjoint({2, 13, 17}), ("base_forbidden_leak", sorted(accepted & {2, 13, 17})))
    need(set(p_list) - accepted == {2, 13, 17}, "base_exclusions_exact")

    reps = {}
    for a in sorted(accepted):
        if 3 < a <= rep_limit and gcd(a, 663) == 1:
            r = a % 663
            if r not in reps:
                reps[r] = a
    need(len(reps) == 384, ("unit_classes_663", len(reps)))
    need(443 % 221 == 1 and 443 % 3 == 2, "crt_multiplier_443")
    need(d_cut % 2 == 0, ("D_cut_even", d_cut))

    for r in range(1, 663):
        if gcd(r, 663) != 1:
            continue
        a = reps[(443 * r) % 663]
        need(3 < a <= rep_limit and a in accepted, ("rep_range", r, a))
        need((r - a) % 221 == 0, ("div_221", r, a))
        need((r - 2 * a) % 3 == 0, ("div_3", r, a))
        d_lo = (base_limit + 1) - a
        need(d_lo > 21000 and (base_limit + 1) - 2 * a > 2000, ("low_cutoff", r, a))
        d_hi = p_max - a
        need(21000 < d_hi < d_cut, ("D_endpoint", r, a, d_hi, d_cut))

    p_ex = 40009
    need(is_prime_trial(p_ex), "p_ex_prime")
    a_ex = reps[(443 * p_ex) % 663]
    d_ex = p_ex - a_ex
    need(d_ex % 442 == 0 and 21000 < d_ex < d_cut and (p_ex - 2 * a_ex) % 3 == 0, "p_ex_check")

    need(q0 == {3, 5, 7, 11}, ("seed_exact", q0))
    need(forbidden == {2, 13, 17}, ("forbidden_set_exact", forbidden))
    need(q0.isdisjoint(forbidden), ("seed_forbidden_leak", q0 & forbidden))

    return {
        "accepted_count": len(accepted),
        "witness_count": witness_count,
        "unit_classes": len(reps),
        "p_ex": p_ex,
    }


# ---------------------------------------------------------------------------
# 3. Direct Ramanujan sums c_q(-N) = mu(q) and signed singular-series extraction
# ---------------------------------------------------------------------------

def verify_ramanujan_sums(
    q_max=1000,
    trig_q_max=60,
    test_ns=(61, 1009, 40009),
    expected_sign=1,
    require_coprime=True,
    run_recurrence=True,
    pi_iv=None,
):
    """Verify c_q(-N) = mu(q) by exact divisor recurrence (q <= q_max) and direct trig sum (q <= trig_q_max)."""
    if pi_iv is None:
        pi_iv = iv_pi()
    need(q_max >= 1 and trig_q_max >= 1, ("ramanujan_dom", q_max, trig_q_max))

    if run_recurrence:
        n_ref = test_ns[-1]
        c_vals = ramanujan_recurrence_table(q_max, n_ref)
        for q in range(1, q_max + 1):
            if (not require_coprime) or gcd(n_ref, q) == 1:
                need(c_vals[q] == expected_sign * mu_val(q), ("ramanujan_exact_recurrence", q, n_ref, c_vals[q]))

    tol = S // 10**6
    for q in range(1, trig_q_max + 1):
        ns_for_q = [n for n in test_ns if (not require_coprime) or gcd(n, q) == 1]
        if require_coprime and (q + 1) not in ns_for_q:
            ns_for_q.append(q + 1)
        mu_q = mu_val(q)
        target = expected_sign * mu_q * S
        for n_val in ns_for_q:
            re_lo = 0
            re_hi = 0
            im_lo = 0
            im_hi = 0
            for a in range(1, q + 1):
                if gcd(a, q) == 1:
                    r = (-a * n_val) % q
                    re_iv, im_iv = iv_exp2pi_signed(r, q, pi_iv)
                    re_lo += re_iv[0]
                    re_hi += re_iv[1]
                    im_lo += im_iv[0]
                    im_hi += im_iv[1]
            need(
                re_lo <= target <= re_hi and (re_hi - re_lo) < tol,
                ("ramanujan_trig_real", q, n_val, mu_q, re_lo, re_hi),
            )
            need(
                im_lo <= 0 <= im_hi and (im_hi - im_lo) < tol,
                ("ramanujan_trig_imag", q, n_val, im_lo, im_hi),
            )
    return {"q_max": q_max, "trig_q_max": trig_q_max}


def verify_singular_series_extraction(q_max=1000, n_ref=40009, extraction_sign=1, mu_power=3):
    """Signed coefficient extraction: sum_{q <= q_max} extraction_sign * mu(q)^mu_power * c_q(-N) / phi(q)^3."""
    need(is_prime_trial(n_ref) and n_ref > q_max, ("ss_n_ref", n_ref, q_max))
    c_vals = ramanujan_recurrence_table(q_max, n_ref)
    phi_tbl = phi_sieve(q_max)
    ss_lo = 0
    ss_hi = 0
    for q in range(1, q_max + 1):
        mq = mu_val(q)
        coeff = extraction_sign * (mq**mu_power) * c_vals[q]
        expected = mq * mq
        need(coeff == expected, ("coeff_extraction_sign", q, coeff, expected))
        if coeff != 0:
            q_phi3 = phi_tbl[q] ** 3
            if coeff > 0:
                ss_lo += coeff * (S // q_phi3)
                ss_hi += coeff * up(S, q_phi3)
            else:
                ss_lo += coeff * up(S, q_phi3)
                ss_hi += coeff * (S // q_phi3)
    if q_max >= 1000:
        need(ss_lo * 10000 > 23005 * S, ("singular_series", ss_lo))
    if q_max == 1000:
        need(ss_hi * 1000 < 2301 * S, ("singular_series_upper", ss_hi))
    iv_check((ss_lo, ss_hi), "singular_series_iv")
    return (ss_lo, ss_hi)


# ---------------------------------------------------------------------------
# 4. Scale, supports, weights, exact 49/144 variance, convolution, singular series
# ---------------------------------------------------------------------------

def verify_phase_support_scale(
    scale_num=437,
    scale_den=160,
    d_cut=D_CUT,
    r_maj=R_MAJ,
    a0_num=87,
    a0_den=100,
    eps0_num=12,
    eps0_den=100,
    b_half_num=30,
    b_half_den=100,
    b_center_num=130,
    b_center_den=100,
    w_deg=16,
    b_deg=24,
    pi_iv=None,
):
    """Outward-interval verification of scale x, supports, E, exact V_v = 160367/3916800, convolution, tails."""
    if pi_iv is None:
        pi_iv = iv_pi()
    need(scale_num > 0 and scale_den > 0, ("scale_pos", scale_num, scale_den))

    mu_v_num = 9 * b_center_num
    mu_v_den = 16 * b_center_den
    g_mu = gcd(mu_v_num, mu_v_den)
    mu_v_num //= g_mu
    mu_v_den //= g_mu
    need(
        scale_num * mu_v_den == scale_den * (2 * mu_v_den + mu_v_num),
        ("scale_centering_ratio", scale_num, scale_den, mu_v_num, mu_v_den),
    )

    x_lo = (scale_den * d_cut) // scale_num
    x_hi = up(scale_den * d_cut, scale_num)
    need(x_lo > 146453 * 10**13, ("x_min", x_lo))
    sx_lo = isqrt_lo(x_lo)
    need(sx_lo > 12101 * 10**5, ("sqrt_x_min", sx_lo))

    w_min_num = a0_den * eps0_den - a0_num * eps0_den - eps0_num * a0_den
    w_min_den = a0_den * eps0_den
    need(w_min_num > 0, ("support_w_nonpositive", w_min_num, w_min_den))
    v_min_num = b_center_num * b_half_den - b_half_num * b_center_den
    v_min_den = 4 * b_center_den * b_half_den
    need(v_min_num > 0, ("support_v_nonpositive", v_min_num, v_min_den))

    two_r = 2 * r_maj
    two_q_hi = isqrt_hi(up(x_hi, 8))
    w_min_prime = (x_lo * w_min_num) // w_min_den
    v_min_prime = (x_lo * v_min_num) // v_min_den
    need(w_min_prime > 17 and w_min_prime > two_r and w_min_prime > two_q_hi, ("support_w", w_min_prime, two_q_hi))
    need(v_min_prime > 17 and v_min_prime > two_r and v_min_prime > two_q_hi, ("support_v", v_min_prime, two_q_hi))
    # Unbounded-x separation: w_min * x > sqrt(x/8) = 2Q for ALL x >= x_lo iff 8 * w_min^2 * x_lo > 1.
    need(8 * w_min_num * w_min_num * x_lo > w_min_den * w_min_den, ("support_w_unbounded_2Q", w_min_num, w_min_den))
    need(8 * v_min_num * v_min_num * x_lo > v_min_den * v_min_den, ("support_v_unbounded_2Q", v_min_num, v_min_den))

    e_20914 = iv_exp_pos(20914, 1000)
    e_41828 = iv_exp_pos(41828, 1000)
    need(e_20914[0] > 12101 * 10**5 * S and e_20914[1] < sx_lo * S, ("e_20914_range", e_20914, sx_lo))
    need(e_41828[0] > 14644 * 10**14 * S and e_41828[1] < x_lo * S, ("e_41828_range", e_41828, x_lo))

    l_x = iv_log_frac(scale_den * d_cut, scale_num)
    need(l_x[0] * 1000 > 41828 * S, ("L0_bound", l_x))
    v_max_num = b_center_num * b_half_den + b_half_num * b_center_den
    v_max_den = b_center_den * b_half_den
    l_16x = iv_log_frac(scale_den * v_max_num * d_cut, scale_num * v_max_den)
    need(l_16x[0] * 1000 > 42298 * S, ("L16_bound", l_16x))

    pi2_iv = iv_mul(pi_iv, pi_iv)
    a0_iv = iv_frac(a0_num, a0_den)
    a0_sq_iv = iv_mul(a0_iv, a0_iv)
    g2_iv = iv_div(pi2_iv, iv_scale(a0_iv, 16))

    var_bw_iv = iv_frac(eps0_num * eps0_num, eps0_den * eps0_den * (2 * w_deg + 3))
    loss_iv = iv_div(iv_mul(var_bw_iv, pi2_iv), iv_scale(a0_sq_iv, 4))
    need(loss_iv[1] * 100000 < 135 * S, ("E_loss", loss_iv))
    e_lo = g2_iv[0] - up(g2_iv[1] * loss_iv[1], S)
    e_hi = g2_iv[1]
    iv_check((e_lo, e_hi), "E_iv")
    need(e_lo * 10000 > 7080 * S and e_hi * 10000 < 7091 * S, ("E_range", e_lo, e_hi))
    e_iv = (e_lo, e_hi)

    one_m_loss = iv_sub((S, S), loss_iv)
    grad_iv = iv_div(pi2_iv, iv_mul(iv_scale(a0_sq_iv, 8), one_m_loss))
    need(grad_iv[1] * 1000 < 1633 * S, ("grad_ratio", grad_iv))

    # Exact product-variance identity for V_v = Var(R * B):
    # Var(R * B) = Var(R) * (E[B])^2 + E[R^2] * Var(B)
    #            = (55/2304) * (169/100) + (49/144) * (9/5100) = 160367 / 3916800 < 0.04095.
    need(49 * 256 - 81 * 144 == 55 * 16, "var_r_identity")
    need(55 * 169 * 51 + 49 * 16 * 9 == 3 * 160367, "vv_exact_num_160367")
    need(2304 * 100 * 51 == 3 * 3916800, "vv_exact_den_3916800")
    need(160367 * 100000 < 4095 * 3916800, "vv_exact_lt_004095")
    er2_iv = iv_frac(81, 256)
    er_sq_iv = iv_frac(49, 144)
    var_r_iv = iv_sub(er_sq_iv, er2_iv)
    es_iv = iv_frac(b_center_num, b_center_den)
    es2_iv = iv_mul(es_iv, es_iv)
    var_s_iv = iv_frac(b_half_num * b_half_num, b_half_den * b_half_den * (2 * b_deg + 3))
    vv_iv = iv_add(
        iv_add(iv_mul(var_r_iv, es2_iv), iv_mul(er2_iv, var_s_iv)),
        iv_mul(var_r_iv, var_s_iv),
    )
    vv_alt_iv = iv_add(iv_mul(var_r_iv, es2_iv), iv_mul(er_sq_iv, var_s_iv))
    vv_exact_iv = iv_frac(160367, 3916800)
    need(vv_iv[0] <= vv_alt_iv[1] and vv_alt_iv[0] <= vv_iv[1], ("vv_consistency", vv_iv, vv_alt_iv))
    need(vv_iv[0] <= vv_exact_iv[1] and vv_exact_iv[0] <= vv_iv[1], ("vv_vs_exact_rat", vv_iv, vv_exact_iv))
    if b_center_num == 130 and b_center_den == 100 and b_half_num == 30 and b_half_den == 100 and b_deg == 24:
        iv_verify_rational(vv_iv, 160367, 3916800, "vv_brackets_exact")
        iv_verify_rational(vv_alt_iv, 160367, 3916800, "vv_alt_brackets_exact")
    need(vv_iv[1] * 100000 < 4095 * S, ("V_v", vv_iv))

    conv_drop = iv_mul(grad_iv, vv_iv)
    conv_iv = iv_sub((S, S), conv_drop)
    need(conv_iv[0] * 10000 > 9331 * S, ("conv_lower", conv_iv))

    four_a0_sq = iv_scale(a0_sq_iv, 16)
    f_den_iv = iv_sub(four_a0_sq, iv_frac(1, 4))
    need(f_den_iv[0] * 100 > 1186 * S, ("fourier_denom", f_den_iv))
    f_den_sq = iv_mul(f_den_iv, f_den_iv)
    tail2_iv = iv_div((S, S), iv_scale(f_den_sq, 12))
    need(tail2_iv[1] * 100000 < 60 * S and tail2_iv[1] * 10000 < 9 * e_lo, ("fourier_tail2", tail2_iv))
    tail16_iv = iv_div(iv_int(2), iv_scale(f_den_sq, 3 * (16**3)))
    need(tail16_iv[1] * 10**7 < 12 * S, ("fourier_tail16", tail16_iv))

    ss_iv = verify_singular_series_extraction(q_max=1000, n_ref=40009)
    raw_main_lo = (ss_iv[0] * conv_iv[0]) // S
    need(raw_main_lo * 10000 > 21465 * S, ("raw_main", raw_main_lo))

    return {
        "x_lo": x_lo,
        "x_hi": x_hi,
        "sx_lo": sx_lo,
        "e_20914": e_20914,
        "e_41828": e_41828,
        "l_x": l_x,
        "l_16x": l_16x,
        "e_iv": e_iv,
        "grad_iv": grad_iv,
        "vv_iv": vv_iv,
        "conv_iv": conv_iv,
        "tail2_iv": tail2_iv,
        "tail16_iv": tail16_iv,
        "ss_iv": ss_iv,
        "raw_main_lo": raw_main_lo,
    }


# ---------------------------------------------------------------------------
# 5. First-principles Rodrigues L^1/L^2/L^infty bounds and Van der Corput
# ---------------------------------------------------------------------------

def _integral_I_rat(m):
    """Exact rational (num, den) for I_m = int_0^1 (1 - u^2)^m du = 2^(2m) * (m!)^2 / (2m+1)!."""
    fm = factorial(m)
    num = (1 << (2 * m)) * fm * fm
    den = factorial(2 * m + 1)
    g = gcd(num, den)
    return (num // g, den // g)


def verify_rodrigues_and_vdc(
    w_a_num=12,
    w_a_den=100,
    w_k=16,
    b_a_num=30,
    b_a_den=100,
    b_k=24,
    a0_num=87,
    a0_den=100,
    pi_iv=None,
):
    """Rodrigues L^1/L^2/L^infty bounds for b_{0.12,16} and b_{0.30,24}, second-derivative norms, VdC."""
    if pi_iv is None:
        pi_iv = iv_pi()
    l2_iv = iv_log_int(2)
    pi2_iv = iv_mul(pi_iv, pi_iv)
    a0_iv = iv_frac(a0_num, a0_den)

    def check_bump(a_num, a_den, k, i_min_milli, c0_cap_num, c0_cap_den, m_cap_int, tag):
        i_num, i_den = _integral_I_rat(k)
        i2_num, i2_den = _integral_I_rat(2 * k)
        i_iv = iv_frac(i_num, i_den)
        need(i_iv[0] * 1000 > i_min_milli * S, (tag, "I_k_lower", i_iv))

        ik_root = iv_mul(i_iv, iv_sqrt(iv_int(2 * k + 1)))
        need(ik_root[0] * 100 > 124 * S, (tag, "I_k_sqrt_2k1", ik_root))

        need(
            i2_num * (i_den**2) * (c0_cap_den**2) < (c0_cap_num**2) * (i_num**2) * i2_den,
            (tag, "L2_base_norm_exact"),
        )
        c0_iv = iv_div(iv_sqrt(iv_frac(i2_num, i2_den)), i_iv)
        need(c0_iv[1] * c0_cap_den < c0_cap_num * S, (tag, "L2_base_norm_iv", c0_iv))

        fk = factorial(k)
        fk_root = iv_kth_root_int(fk, k)
        m_iv = iv_div(iv_scale(fk_root, 2 * a_den), iv_int(a_num))
        need(m_iv[1] < m_cap_int * S, (tag, "M_base_bound", m_iv))

        l2k_sq_num = ((2 * a_den) ** (2 * k)) * (fk * fk) * (i_den * i_den)
        l2k_sq_den = (a_num ** (2 * k)) * (i_num * i_num) * (2 * k + 1)
        need(l2k_sq_num < (m_cap_int ** (2 * k)) * l2k_sq_den, (tag, "rodrigues_L2_k_exact"))

        c0_sq_num = i2_num * (i_den * i_den)
        c0_sq_den = i2_den * (i_num * i_num)
        for j in range(k + 1):
            lhs_num = (c0_sq_num ** (k - j)) * (l2k_sq_num**j)
            lhs_den = (c0_sq_den ** (k - j)) * (l2k_sq_den**j)
            rhs_num = (c0_cap_num ** (2 * k)) * (m_cap_int ** (2 * j * k))
            rhs_den = c0_cap_den ** (2 * k)
            need(lhs_num * rhs_den <= rhs_num * lhs_den, (tag, "plancherel_interp_j", j))

        linf_k_num = (1 << (k - 1)) * fk * (a_den ** (k + 1)) * i_den
        linf_k_den = (a_num ** (k + 1)) * i_num
        need(
            l2k_sq_num * (a_den * a_den) * (linf_k_den * linf_k_den)
            <= 4 * (a_num * a_num) * (linf_k_num * linf_k_num) * l2k_sq_den,
            (tag, "L2_vs_Linfty_k"),
        )
        linf_0_iv = iv_div(iv_int(a_den), iv_scale(i_iv, 2 * a_num))
        need(linf_0_iv[1] * c0_cap_den < c0_cap_num * m_cap_int * S, (tag, "Linfty_0_bound", linf_0_iv))

        return {
            "I_k": i_iv,
            "c0_iv": c0_iv,
            "m_iv": m_iv,
            "m_cap": m_cap_int,
            "c0_cap_iv": iv_frac(c0_cap_num, c0_cap_den),
            "linf_0_iv": linf_0_iv,
            "linf_k_rat": (linf_k_num, linf_k_den),
        }

    bump_w = check_bump(w_a_num, w_a_den, w_k, 216, 2, 1, 114, "rodrigues_w_16")
    bump_b = check_bump(b_a_num, b_a_den, b_k, 178, 21, 10, 66, "rodrigues_b_24")

    w_inf = iv_div(pi_iv, iv_scale(a0_iv, 4))
    w_p1 = iv_div(pi_iv, iv_scale(a0_iv, 2))
    w_pinf = iv_div(pi2_iv, iv_scale(iv_mul(a0_iv, a0_iv), 8))
    w_pp1 = iv_div(pi2_iv, iv_scale(iv_mul(a0_iv, a0_iv), 2))
    need(w_inf[1] * 100 < 91 * S, ("w_inf", w_inf))
    need(w_p1[1] * 100 < 181 * S, ("w_p1", w_p1))
    need(w_pinf[1] * 100 < 163 * S, ("w_pinf", w_pinf))
    need(w_pp1[1] * 100 < 652 * S, ("w_pp1", w_pp1))

    v_inf = iv_scale(l2_iv, 4)
    v_p1 = iv_scale(l2_iv, 8)
    v_pp1 = iv_int(48)
    need(v_inf[1] * 10 < 28 * S, ("v_inf", v_inf))
    need(v_p1[1] * 100 < 555 * S, ("v_p1_555", v_p1))

    def d2_norm(f_pp1, f_p1, delta_int):
        t2 = iv_mul(iv_scale(pi_iv, 4 * delta_int), f_p1)
        t3 = iv_scale(pi2_iv, 4 * delta_int * delta_int)
        return iv_add(iv_add(f_pp1, t2), t3)

    d2_w_16 = d2_norm(w_pp1, w_p1, 16)
    d2_w_2 = d2_norm(w_pp1, w_p1, 2)
    d2_v_16 = d2_norm(v_pp1, v_p1, 16)
    d2_v_2 = d2_norm(v_pp1, v_p1, 2)
    need(d2_w_16[1] < 10480 * S, ("d2_w_16", d2_w_16))
    need(d2_w_2[1] < 210 * S, ("d2_w_2", d2_w_2))
    need(d2_v_16[1] < 11280 * S, ("d2_v_16", d2_v_16))
    need(d2_v_2[1] < 347 * S, ("d2_v_2", d2_v_2))

    c_v_fourier = iv_div(v_pp1, iv_scale(pi2_iv, 4))
    need(c_v_fourier[1] * 100 < 122 * S, ("C_v_fourier", c_v_fourier))
    v1_pp1 = iv_add(iv_add(iv_scale(l2_iv, 96), iv_scale(v_p1, 8)), iv_int(16))
    need(v1_pp1[1] < 130 * S, ("v1_pp1", v1_pp1))
    c_v1_fourier = iv_div(v1_pp1, iv_scale(pi2_iv, 4))
    need(c_v1_fourier[1] * 100 < 330 * S, ("C_v1_fourier", c_v1_fourier))

    # Van der Corput for w: ||psi_w||_inf <= sqrt(w_inf * w_pinf) < 1.22;
    # splitting (0, 2] at delta = w_p1 / (2 * w_pinf) in (0, 2) gives
    # ||psi_w'||_1 <= 4 * sqrt(2 * w_pinf * w_p1) < 9.72 and |I_w(gamma)| < 23.9 / sqrt(|gamma|) < 29 / sqrt(|gamma|).
    need(w_p1[1] < 4 * w_pinf[0], ("psi_w_split_delta_lt_2", w_p1, w_pinf))
    psi_w_inf = iv_sqrt(iv_mul(w_inf, w_pinf))
    psi_w_p1 = iv_scale(iv_sqrt(iv_scale(iv_mul(w_pinf, w_p1), 2)), 4)
    need(psi_w_inf[1] * 100 < 122 * S and psi_w_p1[1] * 100 < 972 * S, ("psi_w_norms", psi_w_inf, psi_w_p1))
    vdc_w = iv_scale(
        iv_sqrt(iv_mul(iv_scale(psi_w_inf, 2), iv_add(iv_scale(psi_w_inf, 4), psi_w_p1))),
        4,
    )
    need(vdc_w[1] * 10 < 239 * S and vdc_w[1] < 29 * S, ("vdc_w", vdc_w))

    # Van der Corput for v via exact psi_eta(r) = eta(r) * r^(-1/2) and s >= 1: < 43.48 < 44 < 48.
    sqrt2 = iv_sqrt(iv_int(2))
    phi_inf = iv_scale(iv_mul(sqrt2, l2_iv), 4)
    phi_tv1 = iv_scale(phi_inf, 2)
    vdc_v_unweighted = iv_div(
        iv_scale(iv_sqrt(iv_mul(iv_scale(phi_inf, 2), iv_add(iv_scale(phi_inf, 4), phi_tv1))), 32),
        iv_int(10),
    )
    need(vdc_v_unweighted[1] < 44 * S and vdc_v_unweighted[1] < 48 * S, ("vdc_v_s_ge_1", vdc_v_unweighted))
    es_m32 = iv_add(
        iv_div(iv_int(1), iv_mul(iv_frac(13, 10), iv_sqrt(iv_frac(13, 10)))),
        iv_mul(iv_frac(15, 8), iv_frac(9, 5100)),
    )
    vdc_v_sharp = iv_mul(vdc_v_unweighted, es_m32)
    need(vdc_v_sharp[1] < 30 * S, ("vdc_v_sharp", vdc_v_sharp))

    return {
        "bump_w": bump_w,
        "bump_b": bump_b,
        "w_inf": w_inf,
        "w_p1": w_p1,
        "d2_w_16": d2_w_16,
        "d2_w_2": d2_w_2,
        "d2_v_16": d2_v_16,
        "d2_v_2": d2_v_2,
        "c_v_fourier": c_v_fourier,
        "vdc_w": vdc_w,
        "vdc_v": vdc_v_unweighted,
    }


# ---------------------------------------------------------------------------
# 6. Zero-count slope 2*atan(20/3), Platt-Trudgian, parity-independent Platt heights,
#    Stieltjes zero sums (7122 / 8457), Eq. (13) at T = 10^8, and Eq. (11)
# ---------------------------------------------------------------------------

def verify_atan_zero_count_bound(claimed_lower=None, pi_iv=None):
    """Outward bracket of 2*atan(20/3) = pi - 2*atan(3/20) in (2.843812, 2.843814), slope < 0.5275 < 0.53."""
    if pi_iv is None:
        pi_iv = iv_pi()
    two_atan = iv_sub(pi_iv, iv_scale(iv_atan_small(3, 20), 2))
    need(
        two_atan[0] * 10**6 > 2843812 * S and two_atan[1] * 10**6 < 2843814 * S,
        ("two_atan_20_3_bracket", two_atan),
    )
    need(two_atan[0] * 10000 > 28438 * S and two_atan[1] * 1000 < 2844 * S, ("two_atan_28438_2844", two_atan))
    if claimed_lower is not None:
        iv_check(claimed_lower, "atan_claimed_lower")
        need(claimed_lower[1] <= two_atan[0], ("atan_invalid_lower_bound", claimed_lower, two_atan))
    slope_iv = iv_div(iv_frac(3, 2), two_atan)
    need(slope_iv[1] * 10000 < 5275 * S and slope_iv[1] * 100 < 53 * S, ("zero_count_slope", slope_iv))
    log_33_20 = iv_log_frac(33, 20)
    need(log_33_20[1] * 100 < 51 * S, ("log_33_20", log_33_20))
    return {"two_atan_20_3": two_atan, "slope_iv": slope_iv}


def verify_platt_heights_only(
    r_maj=R_MAJ,
    odd_num=99 * 10**6,
    even_lin=199,
    even_const=37 * 10**6,
):
    """Verify the smaller Platt height's strict interiority for every primitive conductor d <= 2*r_maj."""
    two_r = 2 * r_maj
    for d in range(1, two_r + 1):
        if d % 2 == 1:
            if d <= r_maj:
                platt_d = max(10**8, 200 * d + 37500000)
                need(odd_num < platt_d, ("platt_odd_q", d, odd_num, platt_d))
                t_2d_scaled = max(odd_num, even_lin * 2 * d + even_const)
                need(t_2d_scaled < 2 * platt_d, ("platt_odd_in_even", d, t_2d_scaled, 2 * platt_d))
        else:
            platt_d = max(10**8, 200 * d + 37500000)
            t_d_scaled = max(odd_num, even_lin * d + even_const)
            need(t_d_scaled < platt_d, ("platt_even_q", d, t_d_scaled, platt_d))

    need(even_lin * two_r + even_const >= 583 * two_r // 2, "T_min_even")
    need(odd_num >= 495 * r_maj, "T_min_odd")
    return {"T_min_even": F(583, 2), "T_min_odd": 495}


def verify_eq13_pw_energy(scale, rodrigues, t_height=10**8):
    """Verify full-circle P_w energy bound int |P_w|^2 <= 1.001 * L * E * x at Platt-Trudgian height T."""
    need(t_height >= 20 and t_height < T_PLATT_TRUDGIAN, ("eq13_height_range", t_height))
    l0_iv = iv_frac(41828, 1000)
    e_iv = scale["e_iv"]
    one_plus_inv_l0 = iv_add((S, S), iv_div((S, S), l0_iv))

    # Low zeros (|gamma| <= T): 1-IBP bound with ||h'||_1 / L <= E/L + 2*(1 + 1/L)*||w||_inf*||w'||_1.
    hp1_per_l = iv_add(
        iv_div(e_iv, l0_iv),
        iv_mul(iv_scale(iv_mul(rodrigues["w_inf"], rodrigues["w_p1"]), 2), one_plus_inv_l0),
    )
    lt = iv_log_int(t_height)
    l20 = iv_log_int(20)
    sum_inv_rho = iv_sub(
        iv_add(iv_add(iv_int(2), iv_scale(lt, 2)), iv_mul(lt, lt)),
        iv_mul(l20, l20),
    )
    low_err = iv_div(
        iv_mul(iv_mul(iv_sqrt(iv_int(2)), hp1_per_l), sum_inv_rho),
        iv_mul(e_iv, iv_int(scale["sx_lo"])),
    )

    # High zeros (|gamma| > T): 4-IBP bound with ||h^(4)||_1 / L <= 64*114^5*(1 + 1/L) + 128*114^4/L.
    m_w = rodrigues["bump_w"]["m_cap"]
    h4_per_l = iv_add(
        iv_scale(one_plus_inv_l0, 64 * (m_w**5)),
        iv_div(iv_int(128 * (m_w**4)), l0_iv),
    )
    tail_fac = iv_mul(iv_frac(8, 3), iv_add(lt, iv_frac(1, 3)))
    high_num = iv_mul(iv_scale(h4_per_l, 16), tail_fac)
    high_den = iv_mul(e_iv, iv_int(t_height**3))
    high_err = iv_div(high_num, high_den)

    tot_err = iv_add(iv_add(low_err, high_err), iv_frac(1, 10**12))
    need(tot_err[1] * 1000 < 1 * S, ("eq13_total_err_0001", t_height, tot_err))
    if t_height == 10**8:
        need(
            low_err[1] * 10**8 < 213 * S and high_err[1] * 10**11 < 143 * S,
            ("eq13_components_1e8", low_err, high_err),
        )
    return {"low_err": low_err, "high_err": high_err, "tot_err": tot_err}


def verify_arc_energy_eq11_finite_max():
    """Test (12) by set inclusion through dn=100 and (11a)-(11b) for A=1000, Q_1/A=10."""
    a_lim = 1000
    k_ratio = 10
    q_lim = a_lim * k_ratio

    phi_tbl = phi_sieve(q_lim)
    mu2 = [1] * (q_lim + 1)
    mu2[0] = 0
    for p in primes_up_to(isqrt_lo(q_lim)):
        p2 = p * p
        for m in range(p2, q_lim + 1, p2):
            mu2[m] = 0

    inv_phi_lo = [0] * (q_lim + 1)
    inv_phi_hi = [0] * (q_lim + 1)
    g_lo = [0] * (q_lim + 1)
    g_hi = [0] * (q_lim + 1)
    acc_lo = 0
    acc_hi = 0
    for m in range(1, q_lim + 1):
        if mu2[m]:
            lo_m = S // phi_tbl[m]
            hi_m = up(S, phi_tbl[m])
            inv_phi_lo[m] = lo_m
            inv_phi_hi[m] = hi_m
            acc_lo += lo_m
            acc_hi += hi_m
        g_lo[m] = acc_lo
        g_hi[m] = acc_hi

    # Exact set-inclusion and injectivity verification of (12) on d*n <= 100.
    for d in range(1, 101):
        sq_divs_d = [k for k in range(1, d + 1) if d % k == 0 and mu2[k]]
        for n in range(1, 100 // d + 1):
            sq_n = {m for m in range(1, n + 1) if mu2[m]}
            sq_dn = {m for m in range(1, d * n + 1) if mu2[m]}
            cop_n = [m for m in range(1, n + 1) if mu2[m] and gcd(m, d) == 1]
            prod_set = {k * m for k in sq_divs_d for m in cop_n}
            need(len(prod_set) == len(sq_divs_d) * len(cop_n), ("eq12_injective", d, n))
            need(sq_n <= prod_set <= sq_dn, ("eq12_set_sandwich", d, n))

    # Exact Ramare and Montgomery-Vaughan directed checks on G(1000) and G(10).
    ram_1000 = iv_add(iv_log_int(a_lim), iv_frac(148, 100))
    mv_10 = iv_add(iv_log_int(k_ratio), iv_frac(107, 100))
    need(g_hi[a_lim] <= ram_1000[0], ("eq10_ramare_1000", g_hi[a_lim], ram_1000))
    need(g_lo[k_ratio] >= mv_10[1], ("eq10_mv_10", g_lo[k_ratio], mv_10))

    # Exhaustive finite-max check over all 7069 pairs (d, n) with d*n <= 1000 at Q/A = 10 >= 6.
    max_ratio_hi = 0
    pair_count = 0
    for d in range(1, a_lim + 1):
        n_max = a_lim // d
        a_d_iv = iv_frac(d, phi_tbl[d])
        gd_n_lo = [0] * (n_max + 1)
        gd_n_hi = [0] * (n_max + 1)
        s_lo = 0
        s_hi = 0
        for m in range(1, k_ratio * n_max + 1):
            if mu2[m] and gcd(m, d) == 1:
                s_lo += inv_phi_lo[m]
                s_hi += inv_phi_hi[m]
            if m <= n_max:
                gd_n_lo[m] = s_lo
                gd_n_hi[m] = s_hi
            if m % k_ratio == 0:
                n = m // k_ratio
                pair_count += 1
                scaled_n = iv_mul(a_d_iv, (gd_n_lo[n], gd_n_hi[n]))
                # Interval compatibility only. The proof of (12) is in the paper.
                need(g_lo[n] <= scaled_n[1] and scaled_n[0] <= g_hi[d * n], ("eq12_numeric", d, n))
                r_hi = up(gd_n_hi[n] * S, s_lo)
                if r_hi > max_ratio_hi:
                    max_ratio_hi = r_hi

    need(pair_count == 7069, ("eq11_pair_count_7069", pair_count))
    g_ratio_iv = iv_div((g_lo[a_lim], g_hi[a_lim]), (g_lo[k_ratio], g_hi[k_ratio]))
    analytic_11b = iv_div(ram_1000, mv_10)
    need(max_ratio_hi < g_ratio_iv[0] and g_ratio_iv[1] < analytic_11b[0], ("eq11_finite_max", max_ratio_hi, g_ratio_iv, analytic_11b))
    return {"pairs_checked": pair_count, "max_ratio_hi": max_ratio_hi}


def verify_q1_bounds(scale, rodrigues, two_atan, pp_factor, pi_iv, x_sqrt_override=None):
    """Verify sharp q = 1 bounds split at T(1) = 99*10^6 < 3*10^12 (|P_w - x*w_hat| < 10^-6*x, |P_v(0) - x| < 2e-7*x)."""
    z20_1 = iv_div(iv_scale(iv_add(iv_log_int(33), iv_frac(46, 10)), 30), two_atan)
    need(z20_1[1] * 10 < 855 * S, ("q1_Z20_85_5", z20_1))

    # Pure |gamma|^(-2) Stieltjes tail (no jump) on 20 < |gamma| <= T(1) = 99*10^6 (strictly inside Platt-Trudgian height):
    sum_inv_g2_q1 = iv_div(iv_mul(iv_frac(106, 100), iv_add(iv_log_int(20), iv_frac(611, 100))), iv_int(20))
    need(sum_inv_g2_q1[1] * 10**6 < 482604 * S, ("q1_sum_inv_g2_0483", sum_inv_g2_q1))

    # High zeros |gamma| > T(1) = 99*10^6 (k = 16 for w, k = 24 for v; both << 10^-75):
    t1_q1 = 99 * 10**6
    cw_q1 = iv_div(iv_scale(iv_add(iv_int(114), iv_scale(pi_iv, 4)), 2), iv_int(t1_q1))
    cv_q1 = iv_div(iv_mul(iv_frac(16, 10), iv_int(66)), iv_int(t1_q1))
    need(80 * t1_q1 * (cw_q1[1] ** 16) * (10**70) < S**16, ("q1_high_w", cw_q1))
    need(84 * t1_q1 * (cv_q1[1] ** 24) * (10**100) < S**24, ("q1_high_v", cv_q1))
    hi_w_q1 = up(80 * t1_q1 * (cw_q1[1] ** 16), S**15)
    hi_v_q1 = up(84 * t1_q1 * (cv_q1[1] ** 24), S**23)

    sx_iv = iv_int(scale["sx_lo"]) if x_sqrt_override is None else x_sqrt_override
    iv_check(sx_iv, "q1_sx_iv")
    pp_w_q1 = iv_div(iv_mul(rodrigues["w_inf"], pp_factor), sx_iv)
    pp_v_q1 = iv_div(iv_mul(iv_frac(28, 10), pp_factor), sx_iv)
    triv_q1 = iv_div(iv_int(101), iv_int(scale["x_lo"]))

    iw_c2_q1 = iv_mul(iv_mul(iv_int(2), iv_sqrt(iv_int(2))), rodrigues["d2_w_2"])
    need(iw_c2_q1[1] < 595 * S, ("q1_Iw_c2_595", iw_c2_q1))
    sum_w_q1 = iv_add(iv_mul(iv_frac(180, 100), z20_1), iv_mul(iw_c2_q1, sum_inv_g2_q1))
    need(sum_w_q1[1] < 442 * S, ("q1_sum_w_442", sum_w_q1))
    err_w_q1 = iv_add(iv_div(sum_w_q1, sx_iv), iv_add(pp_w_q1, iv_add(triv_q1, (0, hi_w_q1))))
    need(err_w_q1[1] * 10**6 < 1 * S and err_w_q1[1] * 10000 < 1 * S, ("q1_pw_err_1e6", err_w_q1))

    u16_32 = iv_mul(iv_frac(16, 10), iv_sqrt(iv_frac(16, 10)))
    iv_c2_q1 = iv_scale(u16_32, 48)
    need(iv_c2_q1[1] < 98 * S, ("q1_Iv_c2_98", iv_c2_q1))
    sum_v_q1 = iv_add(iv_scale(z20_1, 2), iv_mul(iv_c2_q1, sum_inv_g2_q1))
    need(sum_v_q1[1] < 219 * S, ("q1_sum_v_219", sum_v_q1))
    err_v_q1 = iv_add(iv_div(sum_v_q1, sx_iv), iv_add(pp_v_q1, iv_add(triv_q1, (0, hi_v_q1))))
    need(err_v_q1[1] * 10**7 < 2 * S and err_v_q1[1] * 10000 < 4 * S, ("q1_pv0_err_2e7", err_v_q1))
    need(iv_add((S, S), err_v_q1)[1] * 1000 < 1001 * S, ("q1_pv0_eq14_1001", err_v_q1))

    return {"z20_1": z20_1, "err_w_q1": err_w_q1, "err_v_q1": err_v_q1}


def compute_net_main_lo(
    raw_main_lo,
    ss_iv,
    tail16_iv,
    e_iv,
    repl_err,
    h_mid_cost,
    tail_cap_1e5=1,
):
    """Normalize Fourier tail16 debit by 1/E so every term of net_main_lo is in units of E * x^2."""
    tail16_ss_norm = iv_div(iv_mul(ss_iv, tail16_iv), e_iv)
    need(tail16_ss_norm[1] * 100000 < tail_cap_1e5 * S, ("tail16_ss_norm_1e5", tail16_ss_norm))
    net_main_lo = raw_main_lo - tail16_ss_norm[1] - repl_err[1] - h_mid_cost[1]
    need(net_main_lo * 1000 > 2101 * S, ("net_main_2101", net_main_lo))
    return {"tail16_ss_norm": tail16_ss_norm, "net_main_lo": net_main_lo}


def verify_parity_cells(odd_num=99000000, even_lin=199, even_const=37000000,
                        small_ppm=122, full_ppm=1330):
    """Square before comparing. Fraction powers with negative exponent are exact."""
    mass = sum(F(2 * (-1)**i * comb(24, i), 2*i+1) for i in range(25))

    def norm_sq(k):
        coefficients = [(2*i-k, (-1)**i * comb(24, i) * factorial(2*i) // factorial(2*i-k))
                        for i in range(25) if 2*i >= k]
        integral = sum(F(2*a*b, i+j+1) for i, a in coefficients for j, b in coefficients)
        return integral * mass**(-2) * F(10, 3)**(2*k+1)

    def moment(k):
        return (F(2, k+1) * (1 - F(1, 2)**(k+1)))**2

    terms = [comb(48, 2*j) * moment(2*j) * norm_sq(24-j) for j in range(25)]
    common = F(40**2, 49) * (F(8, 5)**49 - 1)
    small, full = F(small_ppm, 10**6), F(full_ppm, 10**6)
    need(0 < small <= full, "parity_caps")
    for i in range(28):
        lo = 126000 + i * 10000
        hi = min(lo + 10000, TWO_R)
        height = max(F(odd_num, hi), even_lin + F(even_const, hi))
        for delta, cap in ((F(2), small), (F(8*R_MAJ, lo), full)):
            omega = F(44, 7) * delta
            poly = sum(t * omega**(2*j) for j, t in enumerate(terms))
            need(common * hi * height**(-46) * poly < cap**2, ("parity_cell", lo, cap))
    need(hi == 400000, "parity_coverage")
    need(F(1, 2304) + F(633*1268, 1210100000) + small + F(4, 10**6) + F(5, 10**14)
         < F(14, 10000), "parity_small_budget")
    need(F(48, 10000) + full + F(4, 10**6) + F(1, 10**12) < F(7, 1000),
         "parity_full_budget")
    return iv_frac(small_ppm, 10**6)[1], iv_frac(full_ppm, 10**6)[1]


def verify_platt_trudgian_and_zero_sums(
    scale,
    rodrigues,
    r_maj=R_MAJ,
    odd_num=99 * 10**6,
    even_lin=199,
    even_const=37 * 10**6,
    pi_iv=None,
    gamma_iv=None,
):
    """Verify (2e)-(2f), dyadic mass (4), Platt heights, Stieltjes zero sums (7122/8457), and section 4 budgets."""
    if pi_iv is None:
        pi_iv = iv_pi()
    if gamma_iv is None:
        gamma_iv = iv_euler_gamma()

    atan_info = verify_atan_zero_count_bound(pi_iv=pi_iv)
    two_atan = atan_info["two_atan_20_3"]
    verify_platt_heights_only(r_maj=r_maj, odd_num=odd_num, even_lin=even_lin, even_const=even_const)
    eq13_info = verify_eq13_pw_energy(scale, rodrigues, t_height=10**8)
    eq11_info = verify_arc_energy_eq11_finite_max()

    # 1. Low-zero zeta sum (2e)-(2f) and Platt-Trudgian dyadic prime mass (4) for Y >= 10^9.
    neg_zp_lo = 0
    for n, p in [(2, 2), (3, 3), (4, 2), (5, 5), (7, 7), (8, 2), (9, 3), (11, 11), (13, 13)]:
        neg_zp_lo += iv_log_int(p)[0] // (n * n)
    need(neg_zp_lo * 1000 > 502 * S, ("neg_zeta_prime_2", neg_zp_lo))
    half_log_pi = iv_div(iv_log_iv(pi_iv), iv_int(2))
    need(half_log_pi[0] * 10000 > 5723 * S, ("half_log_pi", half_log_pi))
    half_gamma = iv_div(gamma_iv, iv_int(2))
    need(half_gamma[0] * 10000 > 2885 * S, ("half_gamma", half_gamma))
    zero_sum_2_hi = iv_frac(3, 2)[1] - neg_zp_lo - half_log_pi[0] - half_gamma[0]
    need(zero_sum_2_hi * 100 < 14 * S, ("zeta_zero_sum_2", zero_sum_2_hi))
    need(300 * 100 > 15 * 1989 and 15 > 14, "zeta_no_zero_below_4_2")
    need(40225 * 10 < 135 * 3000 and 135 * 14 < 2000, "zeta_low_zero_2e")

    e_001 = iv_exp_pos(1, 1000)
    e_m004 = iv_exp_neg(4, 1000)
    t1_pt = 2002
    need(t1_pt * S > (e_001[1] + S) * 1000, ("pt_T1_bound", e_001))
    moll_fac = iv_scale(iv_sub(e_001, (S, S)), 1000)
    moll_4 = iv_pow_int(moll_fac, 4)
    dyadic_main = iv_mul(iv_sub((S, S), iv_div(e_m004, iv_int(2))), moll_4)
    need(dyadic_main[1] * 100000 < 50301 * S, ("dyadic_main", dyadic_main))

    l_2002 = iv_log_int(t1_pt)
    l_20 = iv_log_int(20)
    low_2f = iv_sub(iv_add(iv_add(iv_int(2), iv_scale(l_2002, 2)), iv_mul(l_2002, l_2002)), iv_mul(l_20, l_20))
    need(low_2f[1] < 67 * S, ("zeta_2f_2002", low_2f))
    sqrt_1e9 = iv_sqrt(iv_int(10**9))
    dyadic_low = iv_div(iv_scale(low_2f, 2), sqrt_1e9)
    need(dyadic_low[1] * 100000 < 424 * S, ("dyadic_low", dyadic_low))
    dyadic_mid = iv_div(iv_add(iv_scale(l_2002, 5), iv_frac(5, 4)), sqrt_1e9)
    need(dyadic_mid[1] * 100000 < 127 * S, ("dyadic_mid", dyadic_mid))
    need(2 * (t1_pt**4) * 76 * (10**30) < T_PLATT_TRUDGIAN**4, "dyadic_high_pt")
    dyadic_tot = iv_add(iv_add(dyadic_main, dyadic_low), iv_add(dyadic_mid, iv_frac(1, 10**7)))
    need(dyadic_tot[1] * 100 < 51 * S, ("dyadic_mass_total", dyadic_tot))

    # 2. Uniform proper prime powers p^k <= 2x (k >= 2): < 2.24*sqrt(x), error < 4*10^-6.
    l2_iv = iv_log_int(2)
    log2_2x = iv_div(iv_add(scale["l_x"], l2_iv), l2_iv)
    cbrt_2x = iv_kth_root_int(2 * scale["x_lo"], 3)
    pp_factor = iv_add(
        iv_mul(iv_frac(3, 2), iv_sqrt(iv_int(2))),
        iv_div(iv_mul(iv_mul(iv_frac(3, 2), log2_2x), cbrt_2x), iv_int(scale["sx_lo"])),
    )
    need(pp_factor[1] * 100 < 224 * S, ("proper_prime_power_224", pp_factor))
    sqrt_400k = iv_sqrt(iv_int(2 * r_maj))
    pp_err = iv_div(iv_mul(iv_mul(iv_frac(28, 10), pp_factor), sqrt_400k), iv_int(scale["sx_lo"]))
    need(pp_err[1] * 10**6 < 4 * S, ("pp_err_4e6", pp_err))

    # 3. Critical-line zero count Z_chi(20) via (2c) with outward 2*atan(20/3):
    def z20_bound(d_max):
        return iv_div(iv_scale(iv_add(iv_log_int(33 * d_max), iv_frac(46, 10)), 30), two_atan)

    z20_1k = z20_bound(1000)
    z20_400k = z20_bound(2 * r_maj)
    need(z20_1k[1] < 159 * S, ("Z20_1000_159", z20_1k))
    need(z20_400k[1] < 222 * S, ("Z20_400000_222", z20_400k))

    c_z = iv_frac(53, 100)
    b_z = iv_frac(511, 100)
    alpha2 = iv_frac(106, 100)
    sx_iv = iv_int(scale["sx_lo"])
    sqrt_1k = iv_sqrt(iv_int(1000))

    # 4. M_main (q <= 1000, |delta| <= 16, T(q) >= 99000): Stieltjes low/high/trivial/prime-power caps.
    stieltjes_16 = iv_scale(
        iv_div(iv_add(iv_log_int(odd_num), iv_frac(1, 15)), iv_int(15)),
        32,
    )
    need(stieltjes_16[1] < 40 * S, ("stieltjes_16", stieltjes_16))

    c_w_main = iv_div(iv_scale(iv_add(iv_int(114), iv_scale(pi_iv, 32)), 2), iv_int(99000))
    c_v_main = iv_div(iv_mul(iv_frac(16, 10), iv_add(iv_int(66), iv_scale(pi_iv, 32))), iv_int(99000))
    need(c_w_main[1] * 10000 < 44 * S, ("cw_main", c_w_main))
    need(c_v_main[1] * 10000 < 27 * S, ("cv_main", c_v_main))
    need(80 * 3200000 * (c_w_main[1] ** 16) * (10**29) < S**16, "high_zero_w_main_1e29")
    need(84 * 3200000 * (c_v_main[1] ** 24) * (10**53) < S**24, "high_zero_v_main_1e53")
    hi_zero_w_main_hi = up(80 * 3200000 * (c_w_main[1] ** 16), S**15)
    hi_zero_v_main_hi = up(84 * 3200000 * (c_v_main[1] ** 24), S**23)

    # Trivial-zero error <= 101*sqrt(q)/x < 5e-14 (verified by exact cross-product before rounding to 1/S):
    need(101 * sqrt_400k[1] * (10**14) < 5 * scale["x_lo"] * S, ("triv_err_5e14", sqrt_400k, scale["x_lo"]))
    triv_err_1k = iv_div(iv_scale(sqrt_1k, 101), iv_int(scale["x_lo"]))
    triv_err_400k = iv_div(iv_scale(sqrt_400k, 101), iv_int(scale["x_lo"]))

    def stieltjes_low_sum(d_max, z20_iv, m0_iv, c1_iv, c2_iv, h_int):
        rh = iv_sqrt(iv_int(h_int))
        phi_m = iv_div(c1_iv, rh)
        phi_p = iv_div(c2_iv, iv_int(h_int * h_int))
        need(phi_m[0] >= phi_p[1], ("stieltjes_step_monotone", h_int, phi_m, phi_p))
        ld_h = iv_log_int(d_max * h_int)
        ld_20 = iv_log_int(d_max * 20)
        z_u_h = iv_mul(iv_mul(c_z, iv_int(h_int)), iv_add(ld_h, b_z))
        t_jump = iv_mul(iv_sub(phi_m, phi_p), z_u_h)
        t0 = iv_mul(m0_iv, z20_iv)
        r20 = iv_sqrt(iv_int(20))
        bracket = iv_sub(
            iv_mul(rh, iv_add(ld_h, iv_frac(311, 100))),
            iv_mul(r20, iv_add(ld_20, iv_frac(311, 100))),
        )
        t1 = iv_mul(iv_mul(c1_iv, c_z), bracket)
        t2 = iv_mul(iv_div(iv_mul(iv_scale(c2_iv, 2), c_z), iv_int(h_int)), iv_add(ld_h, iv_frac(611, 100)))
        return iv_add(iv_add(t0, t_jump), iv_add(t1, t2))

    iw_c2 = iv_mul(iv_mul(iv_int(2), iv_sqrt(iv_int(2))), rodrigues["d2_w_16"])
    need(iw_c2[1] < 29660 * S, ("Iw_c2", iw_c2))
    sum_w_low = stieltjes_low_sum(1000, z20_1k, iv_frac(180, 100), iv_int(29), iv_int(29660), 102)
    need(sum_w_low[1] < 7122 * S, ("sum_Iw_stieltjes_7122", sum_w_low))
    err_w_main = iv_add(
        iv_add(iv_div(iv_mul(sqrt_1k, sum_w_low), sx_iv), pp_err),
        iv_add(triv_err_1k, (0, hi_zero_w_main_hi)),
    )
    need(err_w_main[1] * 100000 < 19 * S and err_w_main[1] * 100000 < 33 * S, ("err_w_main", err_w_main))

    u16_32 = iv_mul(iv_frac(16, 10), iv_sqrt(iv_frac(16, 10)))
    iv_c2 = iv_mul(u16_32, rodrigues["d2_v_16"])
    need(iv_c2[1] < 22900 * S, ("Iv_c2", iv_c2))
    sum_v_low = stieltjes_low_sum(1000, z20_1k, iv_int(2), iv_int(48), iv_int(22900), 62)
    need(sum_v_low[1] < 8457 * S, ("sum_Iv_stieltjes_8457", sum_v_low))
    err_v_main = iv_add(
        iv_add(iv_div(iv_mul(sqrt_1k, sum_v_low), sx_iv), pp_err),
        iv_add(triv_err_1k, (0, hi_zero_v_main_hi)),
    )
    need(err_v_main[1] * 100000 < 23 * S and err_v_main[1] * 100000 < 42 * S, ("err_v_main", err_v_main))

    # 5. High-zero Stieltjes prefactor <= 40 * T^(-23) for k = 24 and max T(q)*sqrt(q):
    stieltjes_24 = iv_scale(
        iv_add(iv_div(iv_log_int(even_lin * 2 * r_maj + even_const), iv_int(23)), iv_frac(1, 529)),
        48,
    )
    need(stieltjes_24[1] < 40 * S, ("stieltjes_24", stieltjes_24))
    need(r_maj == R_MAJ and odd_num == 99000000 and even_lin == 199 and even_const == 37000000,
         "parity_parameters")
    need(even_lin * 126000 + even_const <= odd_num, "small_q_height")
    need(iv_div(iv_int(odd_num), iv_sqrt(iv_int(126000)))[1] < 280000 * S,
         "odd_large_q_T_sqrt_q")
    small_even, full_even = verify_parity_cells(odd_num, even_lin, even_const)
    tsq_reg2 = iv_div(iv_int(odd_num), iv_sqrt(iv_int(1001)))
    need(tsq_reg2[1] < 3130000 * S, ("T_sqrt_q_reg2", tsq_reg2))

    pref_reg1 = iv_mul(iv_mul(rodrigues["bump_b"]["c0_cap_iv"], stieltjes_24), iv_int(odd_num))
    pref_reg2 = iv_mul(iv_mul(rodrigues["bump_b"]["c0_cap_iv"], stieltjes_24), iv_int(3140000))
    pref_reg3 = iv_mul(iv_mul(rodrigues["bump_b"]["c0_cap_iv"], stieltjes_24), iv_int(280000))

    # 6. M_mid with 1000 < q <= 400000 and |delta| <= 2 (P_v only):
    cv_case2_reg2 = iv_div(
        iv_mul(iv_frac(16, 10), iv_add(iv_int(66), iv_scale(pi_iv, 4))),
        iv_div(iv_int(odd_num), iv_int(126000)),
    )
    need(cv_case2_reg2[1] * 1000 < 160 * S, ("cv_case2_reg2", cv_case2_reg2))
    need(pref_reg2[1] * (cv_case2_reg2[1] ** 24) * (10**11) < 3 * (S**25), "high_zero_case2_reg2_3e11")
    hi_zero_case2_reg2 = iv_mul_pow_hi(pref_reg2, cv_case2_reg2, 24)

    cv_case2_odd = iv_div(iv_mul(iv_frac(16, 10), iv_add(iv_int(66), iv_scale(pi_iv, 4))), iv_int(495))
    need(cv_case2_odd[1] * 1000 < 255 * S, ("cv_case2_odd", cv_case2_odd))
    hi_zero_case2_odd = iv_mul_pow_hi(pref_reg3, cv_case2_odd, 24)
    need(hi_zero_case2_odd * (10**6) < 1 * S, ("high_zero_case2_odd_1e6", hi_zero_case2_odd))

    hi_zero_case2_all = max(small_even, hi_zero_case2_reg2, hi_zero_case2_odd)

    iv_c2_d2 = iv_mul(u16_32, rodrigues["d2_v_2"])
    need(iv_c2_d2[1] < 705 * S, ("Iv_c2_d2", iv_c2_d2))
    sum_inv_g2 = iv_div(iv_mul(alpha2, iv_add(iv_log_int(2 * r_maj * 20), iv_frac(611, 100))), iv_int(20))
    need(sum_inv_g2[1] * 10**6 < 1166263 * S, ("sum_inv_gamma2_d2", sum_inv_g2))
    sum_v_d2 = iv_add(iv_scale(z20_400k, 2), iv_mul(iv_c2_d2, sum_inv_g2))
    need(sum_v_d2[1] < 1268 * S and sum_v_d2[1] < 1298 * S, ("sum_Iv_mid_d2", sum_v_d2))

    phi400k = phi_sieve(2 * r_maj)
    min_phi_1k_10k = min(phi400k[1001:10001])
    min_phi_10k_400k = min(phi400k[10001 : 2 * r_maj + 1])
    need(min_phi_1k_10k == 240, ("min_phi_1001_10000", min_phi_1k_10k))
    need(min_phi_10k_400k == 2304, ("min_phi_10001_400000", min_phi_10k_400k))

    pv_mid_10k = iv_add(
        iv_frac(1, min_phi_1k_10k),
        iv_add(
            iv_div(iv_scale(sum_v_d2, 100), sx_iv),
            iv_add((0, hi_zero_case2_reg2), iv_add(pp_err, triv_err_400k)),
        ),
    )
    pv_mid_400k = iv_add(
        iv_frac(1, min_phi_10k_400k),
        iv_add(
            iv_div(iv_mul(sqrt_400k, sum_v_d2), sx_iv),
            iv_add((0, hi_zero_case2_all), iv_add(pp_err, triv_err_400k)),
        ),
    )
    need(pv_mid_10k[1] * 10000 < 44 * S, ("pv_mid_10k", pv_mid_10k))
    need(pv_mid_400k[1] * 10000 < 14 * S, ("pv_mid_400k", pv_mid_400k))

    # 7. M_mid with |delta| > 2 (q <= 400000, |delta| <= B <= 8R/q):
    cv_reg1 = iv_div(
        iv_mul(iv_frac(16, 10), iv_add(iv_int(66 * 1000), iv_scale(pi_iv, 2 * 1600000))),
        iv_int(odd_num),
    )
    cv_reg2 = iv_div(
        iv_mul(iv_frac(16, 10), iv_add(iv_int(66 * 126000), iv_scale(pi_iv, 2 * 1600000))),
        iv_int(odd_num),
    )
    cv_reg3_odd = iv_div(
        iv_mul(iv_frac(16, 10), iv_add(iv_int(66 * r_maj), iv_scale(pi_iv, 2 * 800000))),
        iv_int(odd_num),
    )

    need(cv_reg1[1] * 1000 < 164 * S, ("cv_reg1", cv_reg1))
    need(cv_reg2[1] * 1000 < 298 * S, ("cv_reg2", cv_reg2))
    need(cv_reg3_odd[1] * 1000 < 296 * S, ("cv_reg3_odd", cv_reg3_odd))

    hi_zero_reg1 = iv_mul_pow_hi(pref_reg1, cv_reg1, 24)
    hi_zero_reg2 = iv_mul_pow_hi(pref_reg2, cv_reg2, 24)
    hi_zero_reg3_odd = iv_mul_pow_hi(pref_reg3, cv_reg3_odd, 24)
    need(hi_zero_reg1 * (10**8) < 1 * S, ("high_zero_reg1_1e8", hi_zero_reg1))
    need(hi_zero_reg2 * 100000 < 7 * S, ("high_zero_reg2", hi_zero_reg2))
    need(hi_zero_reg3_odd * 100000 < 1 * S, ("high_zero_reg3_odd_1e5", hi_zero_reg3_odd))
    hi_zero_mid_all = max(hi_zero_reg1, hi_zero_reg2, hi_zero_reg3_odd, full_even)

    # Critical-line residual IBP tail (H_1 < |gamma| <= T(q), extra r^(-1/2) <= 2) at exact e^20.914: < 3.3e-14.
    need(168 * 66 * (10**6) * (10**15) * S < 33 * (4**24) * scale["e_20914"][0], "mid_res_ibp_tail_33e14")
    mid_res_ibp_hi = up(168 * 66 * (10**6) * S * S, (4**24) * scale["e_20914"][0])

    qh1_max = 423 * (2 * r_maj) + 41 * (8 * r_maj)
    need(qh1_max < 235 * 10**6, ("qH1_max", qh1_max))
    sq_qh1 = iv_sqrt(iv_int(qh1_max))
    log_qh1 = iv_add(iv_log_int(qh1_max), b_z)
    need(sq_qh1[1] < 15330 * S and log_qh1[1] * 10 < 244 * S, ("qH1_factors", sq_qh1, log_qh1))
    low_mid_num = iv_add(
        iv_mul(sqrt_400k, iv_scale(z20_400k, 2)),
        iv_mul(iv_mul(iv_int(48), alpha2), iv_mul(sq_qh1, log_qh1)),
    )
    # Divide by exact exp(20.914) (not sqrt(x_*)) because exp(-20.914*(z - 1)) is factored out:
    mid_low_coeff = iv_div(low_mid_num, scale["e_20914"])
    need(mid_low_coeff[1] * 10000 < 160 * S, ("mid_low_coeff_00160", mid_low_coeff))

    mv_q1k_d16 = iv_div(rodrigues["c_v_fourier"], iv_int(256))
    need(mv_q1k_d16[1] * 10000 < 48 * S, ("mv_q1k_d16", mv_q1k_d16))
    mid_static_hi = (
        max(mv_q1k_d16[1], iv_frac(1, min_phi_1k_10k)[1])
        + hi_zero_mid_all
        + pp_err[1]
        + triv_err_400k[1]
        + mid_res_ibp_hi
    )
    need(mid_static_hi * 10000 < 70 * S, ("mid_static_00070", mid_static_hi))

    # 8. Sharp q = 1 bounds, principal projection H (0.998 / 1.00048), (15), and net main term (1/E-normalized):
    q1_info = verify_q1_bounds(scale, rodrigues, two_atan, pp_factor, pi_iv)
    two_err_w_q1 = iv_scale(q1_info["err_w_q1"], 2)
    need(two_err_w_q1[1] * 10000 < 2 * S, ("q1_two_err_0002", two_err_w_q1))

    e_lo_rt = iv_sqrt((scale["e_iv"][0], scale["e_iv"][0]))
    h_lo_rt = iv_sub(iv_sqrt(iv_frac(9991, 10000)), iv_div(iv_frac(2, 10000), e_lo_rt))
    need(iv_mul(h_lo_rt, h_lo_rt)[0] * 1000 > 998 * S, ("eq15_H_lower_0998", h_lo_rt))
    h_hi_rt = iv_add((S, S), iv_div(iv_frac(2, 10000), e_lo_rt))
    h_int_fac = iv_mul(h_hi_rt, h_hi_rt)
    need(h_int_fac[1] * 100000 < 100048 * S, ("H_integral_upper_100048", h_int_fac))

    g2q_offset = iv_sub(iv_frac(107, 100), iv_div(iv_scale(l2_iv, 3), iv_int(2)))
    need(g2q_offset[0] * 1000 > 30 * S, ("G2Q_offset_0030", g2q_offset))
    z_energy_r1_coeff = iv_mul(iv_frac(502, 1000), iv_frac(41828, 1000))
    need(z_energy_r1_coeff[1] * 100 < 2102 * S, ("Z_energy_r1_2102", z_energy_r1_coeff))

    g1k_hi = iv_add(iv_log_int(1000), iv_frac(148, 100))
    need(g1k_hi[1] * 100 < 839 * S and g1k_hi[1] * 10 < 84 * S, ("G1000_hi_8_4", g1k_hi))
    denom_1k = iv_sub(
        iv_add(iv_frac(20914, 1000), iv_frac(107, 100)),
        iv_add(iv_div(iv_scale(l2_iv, 5), iv_int(2)), iv_log_int(1000)),
    )
    pw_mmain = iv_div(iv_mul(g1k_hi, iv_mul(iv_frac(1001, 1000), iv_frac(41828, 1000))), denom_1k)
    need(pw_mmain[1] * 10 < 265 * S, ("pw_mmain_26_5", pw_mmain))
    mv_mmain = iv_div(iv_mul(g1k_hi, iv_frac(28, 10)), scale["e_iv"])
    need(mv_mmain[1] * 10 < 333 * S, ("mv_mmain_33_3", mv_mmain))

    # Dyadic restoration group L^2 bound 58 + 3j:
    u0_gj = iv_log_int(4 * r_maj)
    gj_c58 = iv_mul(iv_frac(1001, 1000), iv_add(iv_scale(u0_gj, 4), iv_frac(34, 10)))
    gj_c3 = iv_mul(iv_frac(1001, 1000), iv_scale(l2_iv, 4))
    need(gj_c58[1] < 58 * S and gj_c3[1] < 3 * S, ("gj_energy_58_3j", gj_c58, gj_c3))
    need(
        iv_sub(iv_add(u0_gj, iv_frac(145, 100)), iv_div(iv_scale(l2_iv, 3), iv_int(2)))[0] > iv_log_int(6)[1],
        "gj_q_over_a_gt_6",
    )

    # Major-arc replacement cost (conservative 0.00042 / 0.00033 -> cross < 0.01533, total < 0.027):
    cross_cons = iv_mul(
        iv_mul(iv_frac(33, 100000), iv_add(iv_sqrt(iv_frac(265, 10)), iv_sqrt(iv_frac(84, 10)))),
        iv_sqrt(iv_frac(333, 10)),
    )
    need(cross_cons[1] * 100000 < 1533 * S and 1113 + 1533 < 2700, ("mmain_cross_001533", cross_cons))
    repl_err = iv_add(
        iv_mul(iv_frac(42, 100000), iv_frac(265, 10)),
        cross_cons,
    )
    need(repl_err[1] * 1000 < 27 * S, ("mmain_repl_0027", repl_err))

    # Mid-arc H-cost with explicit 1.00048 common-H upper factor (< 0.018):
    h_cost_10k = iv_mul(iv_mul(h_int_fac, iv_add(iv_log_int(10), iv_frac(41, 100))), iv_frac(44, 10000))
    h_cost_400k = iv_mul(iv_mul(h_int_fac, iv_add(iv_log_int(40), iv_frac(41, 100))), iv_frac(14, 10000))
    h_mid_cost = iv_add(h_cost_10k, h_cost_400k)
    need(h_mid_cost[1] * 1000 < 18 * S, ("mmid_H_cost_0018", h_mid_cost))

    net_info = compute_net_main_lo(
        scale["raw_main_lo"],
        scale["ss_iv"],
        scale["tail16_iv"],
        scale["e_iv"],
        repl_err,
        h_mid_cost,
    )
    net_main_lo = net_info["net_main_lo"]

    # Regime II mid-arc Z-energy < 28:
    g400k_hi = iv_add(iv_log_int(2 * r_maj), iv_frac(148, 100))
    den_r2_z = iv_sub(
        iv_add(iv_frac(27606, 1000), iv_frac(107, 100)),
        iv_add(iv_div(iv_scale(l2_iv, 3), iv_int(2)), iv_log_int(2 * r_maj)),
    )
    z_m2_check = iv_div(iv_mul(g400k_hi, iv_frac(2775, 100)), den_r2_z)
    need(z_m2_check[1] < 28 * S, ("reg2_mmid_Z_28", z_m2_check))

    return {
        "two_atan": two_atan,
        "pp_factor": pp_factor,
        "q1_info": q1_info,
        "eq13_info": eq13_info,
        "eq11_info": eq11_info,
        "err_w_main": err_w_main,
        "err_v_main": err_v_main,
        "pv_mid_10k": pv_mid_10k,
        "pv_mid_400k": pv_mid_400k,
        "mid_static_hi": mid_static_hi,
        "mid_low_coeff": mid_low_coeff,
        "repl_err": repl_err,
        "h_mid_cost": h_mid_cost,
        "tail16_ss_norm": net_info["tail16_ss_norm"],
        "net_main_lo": net_main_lo,
    }


# ---------------------------------------------------------------------------
# 7. Harmonic lambda bounds (0.61 & 0.51, d = 467197 witness), diagonalized
#    divisor mean-square bounds, and dyadic restoration (5.808 + 0.104j -> 722.512)
# ---------------------------------------------------------------------------

def verify_lambda_harmonic_bound(
    slack_num=61,
    slack_den=100,
    cap_num=122,
    cap_den=100,
    gamma_iv=None,
    pi_iv=None,
):
    """Verify |lambda_d| <= 1 + 0.61/2.80 < 1.22 (d = 467197 witness), 0.51 tail (t >= 36), and small-M bounds."""
    if gamma_iv is None:
        gamma_iv = iv_euler_gamma()
    if pi_iv is None:
        pi_iv = iv_pi()

    d_wit = 467197
    need(is_prime_trial(d_wit), ("d467197_prime", d_wit))

    # At W/U = 17.01 (z ~ 1.01988 in Regime I): U < 467197 <= W/17, so A(467197) = H_17 / log(17.01).
    d1_wit = iv_log_frac(1701, 100)
    need(d1_wit[0] * 100 > 280 * S, ("d467197_D1_ge_280", d1_wit))
    z_wit = iv_div(iv_sub(d1_wit, iv_frac(110, 100)), iv_frac(170, 100))
    need(z_wit[0] > S and z_wit[1] * 100 < 132 * S, ("d467197_z_in_reg1", z_wit))
    u_wit = iv_exp_pos_iv(iv_mul(iv_frac(1280, 100), z_wit))
    w_wit = iv_mul(iv_frac(1701, 100), u_wit)
    need(u_wit[1] < d_wit * S, ("d467197_gt_U", u_wit, d_wit))
    need(17 * d_wit * S < w_wit[0] and 18 * d_wit * S > w_wit[1], ("d467197_exact_17_terms", w_wit, d_wit))

    h17_lo = sum(S // j for j in range(1, 18))
    h17_hi = sum(up(S, j) for j in range(1, 18))
    h17_iv = (h17_lo, h17_hi)
    excess_17 = iv_sub(h17_iv, d1_wit)
    need(excess_17[0] * 1000 > 605 * S, ("d467197_excess_gt_0605", excess_17))
    a_467197 = iv_div(h17_iv, d1_wit)

    slack_iv = iv_frac(slack_num, slack_den)
    bound_iv = iv_add((S, S), iv_div(slack_iv, iv_frac(28, 10)))
    need(a_467197[1] <= bound_iv[0], ("d467197_slack_violation", a_467197, bound_iv))

    # Elementary Chebyshev (psi_0(t) <= 1.5*t, <= 1.442*t for t >= 100) and factorial/Legendre bounds:
    l2_iv = iv_log_int(2)
    psi_acc = (0, 0)
    for n in range(1, 101):
        m_tmp = n
        p_base = 0
        d_p = 2
        while d_p * d_p <= m_tmp:
            if m_tmp % d_p == 0:
                while m_tmp % d_p == 0:
                    m_tmp //= d_p
                p_base = d_p if m_tmp == 1 else 0
                break
            d_p += 1
        else:
            if n >= 2:
                p_base = n
        if p_base >= 2:
            psi_acc = iv_add(psi_acc, iv_log_int(p_base))
        need(psi_acc[1] * 100 < 105 * n * S, ("chebyshev_small_psi", n, psi_acc))
    for n in range(32, 100):
        ceiling = (n - 1).bit_length()
        need((2*n + ceiling - 1) * l2_iv[1] * 2 < 3*n*S, ("chebyshev_ceiling", n))
    cheb_100 = iv_add(iv_scale(l2_iv, 2), iv_div(iv_log_int(100), iv_int(100)))
    need(cheb_100[1] * 1000 < 1442 * S, ("chebyshev_ge100_1442", cheb_100))
    need(
        iv_add(iv_div(iv_add((S, S), l2_iv), iv_int(4)), iv_frac(5, 10))[1] < S,
        "legendre_upper_m4_1",
    )
    need(
        iv_add(iv_div(iv_add((S, S), iv_div(iv_log_int(100), iv_int(2))), iv_int(100)), iv_frac(442, 1000))[1] * 10 < 5 * S,
        "legendre_upper_m100_05",
    )
    need(
        iv_add(iv_div(l2_iv, iv_int(2)), iv_div(iv_log_int(3), iv_int(3)))[1] < iv_add(iv_log_int(3), (S, S))[0],
        "legendre_upper_m3",
    )

    # Universal 0.61 proof for all d >= 1 and D1 >= 2.80:
    #   d > U, m <= 15: H_15 < 2.80 + 0.61; m >= 16: gamma + 1/32 < 0.61;
    #   d <= U: k = 1 gives log(2) + gamma - 1 + 1/32 < 0.44 < 0.61; k >= 2 gives log(3/2) + 1/32 < 0.44 < 0.61.
    h15_hi = sum(up(S, j) for j in range(1, 16))
    need(h15_hi < iv_add(iv_frac(28, 10), slack_iv)[0], ("harmonic_h15_bound", h15_hi, slack_iv))
    univ_m16 = iv_add(gamma_iv, iv_frac(1, 32))
    need(slack_iv[0] >= univ_m16[1], ("harmonic_universal_m_ge_16", slack_iv, univ_m16))
    k1_excess = iv_add(iv_sub(iv_add(l2_iv, gamma_iv), (S, S)), iv_frac(1, 32))
    k2_excess = iv_add(iv_log_frac(3, 2), iv_frac(1, 32))
    need(k1_excess[1] * 100 < 44 * S and k1_excess[1] <= slack_iv[0], ("harmonic_k1_bound", k1_excess, slack_iv))
    need(k2_excess[1] * 100 < 44 * S and k2_excess[1] <= slack_iv[0], ("harmonic_k2_bound", k2_excess, slack_iv))
    h16_hi = sum(up(S, j) for j in range(1, 17))
    a_m16 = iv_div((0, h16_hi), iv_frac(28, 10))
    need(a_m16[1] <= bound_iv[0], ("harmonic_m_le_16", a_m16, bound_iv))
    need(bound_iv[1] * cap_den < cap_num * S, ("lambda_cap_122", bound_iv))

    # Harmonic tail bounds |H_{floor(t)} - log(t) - gamma| <= 0.60/t (t >= 1), 0.51/t (t >= 36), 0.5001/t (t >= 888):
    err_m1 = iv_scale(iv_sub(iv_add(l2_iv, gamma_iv), (S, S)), 2)
    need(err_m1[1] * 100 < 55 * S and err_m1[1] * 100 < 60 * S, ("harmonic_m1_060", err_m1))
    need(7 * 100 < 12 * 60, "harmonic_m2_euler_maclaurin_060")
    need((139968 // 2 + 139968 // 432 + 1) * 100 < 51 * 139968, "harmonic_m36_euler_maclaurin_051")
    h36_lo = sum(S // j for j in range(1, 37))
    err36_hi = iv_scale(iv_sub(iv_add(iv_log_int(37), gamma_iv), (h36_lo, h36_lo)), 37)
    need(err36_hi[1] * 100 < 51 * S, ("harmonic_m36_direct_051", err36_hi))
    need(iv_exp_pos(1280, 100)[0] > 36 * 10000 * S, "u_r1_div_1e4_gt_36")
    # For m >= 888: 1/2 + 1/(12*888) + 1/(3*888^3) < 0.5001, and U_r2 / 10^4 > e^16 / 10^4 > 888, e^4.05 > 36:
    d888 = 3 * (888**3)
    need((d888 // 2 + (888**2) // 4 + 1) * 10000 < 5001 * d888, "harmonic_m888_euler_maclaurin_05001")
    need(iv_exp_pos(16, 1)[0] > 888 * 10000 * S, "u_r2_div_1e4_gt_888")
    need(iv_exp_pos(405, 100)[0] > 36 * S, "e405_gt_36")

    # Small-M mean-square constants (Regime I: 0.34 / 0.69; Regime II: exact e^-4.05 multipliers -> 0.32 / 0.65 -> 0.34):
    e_m28 = iv_exp_neg(28, 10)
    kap_hi = iv_mul(iv_frac(60, 100), iv_add((S, S), e_m28))
    kap_lo = iv_mul(iv_frac(51, 100), iv_add((S, S), e_m28))
    need(kap_hi[1] * 1000 < 637 * S and kap_lo[1] * 1000 < 542 * S, ("small_m_kappas", kap_hi, kap_lo))

    odd_cube = (0, 0)
    for k in range(21):
        odd_cube = iv_add(odd_cube, iv_frac(1, (2 * k + 1) ** 3))
    odd_cube = iv_add(odd_cube, iv_frac(1, 4 * 41 * 41))
    pi2_over_8 = iv_div(iv_mul(pi_iv, pi_iv), iv_int(8))
    odd_sum_162 = iv_mul(iv_mul(pi2_over_8, pi2_over_8), odd_cube)
    need(odd_sum_162[1] * 100 < 162 * S, ("small_m_odd_sum_162", odd_sum_162))

    one_p_l1e4 = iv_add((S, S), iv_div(iv_log_int(10000), iv_int(2)))
    sm_r1_hi = iv_mul(kap_hi, iv_sqrt(iv_add(iv_div(odd_sum_162, iv_int(6)), iv_div(iv_mul(one_p_l1e4, one_p_l1e4), iv_int(10000)))))
    sm_r1_lo = iv_mul(kap_lo, iv_sqrt(odd_sum_162))
    need(sm_r1_hi[1] * 100 < 34 * S and sm_r1_lo[1] * 100 < 69 * S, ("small_m_r1_034_069", sm_r1_hi, sm_r1_lo))

    # Regime II: W/d > e^4.05 > 36 => 0.60 + 0.51*e^-4.05 < 0.61; M < 10^4 => U/d > 888 => 0.5001*(1 + e^-4.05) < 0.51.
    e_m405 = iv_exp_neg(405, 100)
    kap_r2_hi = iv_add(iv_frac(60, 100), iv_mul(iv_frac(51, 100), e_m405))
    kap_r2_lo = iv_mul(iv_frac(5001, 10000), iv_add((S, S), e_m405))
    need(kap_r2_hi[1] * 100 < 61 * S and kap_r2_lo[1] * 100 < 51 * S, ("small_m_r2_kappas", kap_r2_hi, kap_r2_lo))

    half_l1e4_p1 = iv_add(iv_div(iv_log_int(10000), iv_int(2)), (S, S))
    sm_r2_hi = iv_mul(
        kap_r2_hi,
        iv_sqrt(iv_add(iv_div(odd_sum_162, iv_int(6)), iv_div(iv_mul(half_l1e4_p1, half_l1e4_p1), iv_int(10000)))),
    )
    sm_r2_lo = iv_mul(kap_r2_lo, iv_sqrt(odd_sum_162))
    need(sm_r2_hi[1] * 100 < 32 * S and sm_r2_lo[1] * 100 < 65 * S, ("small_m_r2_032_065", sm_r2_hi, sm_r2_lo))
    sm_r2_int = iv_add(iv_frac(32, 100), iv_mul(iv_frac(33, 100), iv_sqrt(iv_div(iv_int(10000), iv_exp_pos(16, 1)))))
    need(sm_r2_int[1] * 100 < 34 * S, ("small_m_r2_int_034", sm_r2_int))

    return {"a_467197": a_467197, "bound_iv": bound_iv, "sm_r2_int": sm_r2_int}


def verify_divisor_mean_square(
    c1_override=None,
    c1_r2n_override=None,
    c1_r2f_override=None,
    gamma_iv=None,
    pi_iv=None,
):
    """Unified diagonalized divisor quadratic bound (19)-(20) across Regime I and Regime II near/far (C_diag = 7.40, C_rem = 0.867)."""
    if gamma_iv is None:
        gamma_iv = iv_euler_gamma()
    if pi_iv is None:
        pi_iv = iv_pi()
    l2_iv = iv_log_int(2)

    # 1. First-principles derivation of ALL error terms in C_diag <= 7.40 and l^1 sum <= 0.85 (worst at Regime I z = 1):
    primes_97 = primes_up_to(97)
    s_odd_97 = (0, 0)
    for p in primes_97:
        if p >= 3:
            s_odd_97 = iv_add(s_odd_97, iv_div(iv_log_int(p), iv_int(p * (p - 1))))
    tail_100 = iv_mul(iv_frac(100, 99), iv_div(iv_add(iv_log_int(100), (S, S)), iv_int(100)))
    c_odd_primes = iv_add(s_odd_97, tail_100)
    need(c_odd_primes[1] * 1000 < 456 * S, ("divisor_odd_prime_sum_0456", c_odd_primes))

    u_r1 = iv_exp_pos(128, 10)
    w_r1 = iv_exp_pos(156, 10)
    ud1_r1 = iv_mul(u_r1, iv_frac(28, 10))
    # Compare slopes and intercepts of (log(T/W) + gamma + log(2) + 2) and 8.6 D1.
    for slope, d_slope, offset in [(1450, 170, 110), (2000, 400, 80), (1975, 325, 80)]:
        need(10*slope < 86*d_slope, "lead_slope")
        need(1000*(gamma_iv[1]+l2_iv[1]+2*S) < 96*offset*S, "lead_intercept")
    err_lead = iv_div(iv_mul(iv_frac(86, 10), iv_frac(64, 100)), u_r1)
    err_w_abel = iv_div(iv_frac(36, 10), u_r1)
    err_cl = iv_div(iv_mul(iv_frac(96, 100), iv_frac(166, 10)), ud1_r1)
    log2_w = iv_div(iv_frac(156, 10), l2_iv)
    sqrt_w = iv_exp_pos(78, 10)
    cbrt_w = iv_exp_pos(52, 10)
    err_ml = iv_div(
        iv_mul(
            iv_frac(64, 100),
            iv_add(
                iv_frac(156, 10),
                iv_add(iv_mul(iv_frac(3, 2), sqrt_w), iv_mul(iv_mul(iv_frac(3, 2), log2_w), cbrt_w)),
            ),
        ),
        ud1_r1,
    )
    need(err_ml[1] * 1000 < 7 * S, ("divisor_err_ml_0007", err_ml))
    need(err_cl[1] * 1000 < 1 * S and err_lead[1] * 1000 < 1 * S and err_w_abel[1] * 1000 < 1 * S, "divisor_small_errs")

    const_diag = iv_add(
        iv_add(iv_add(gamma_iv, iv_scale(l2_iv, 4)), iv_int(2)),
        iv_add(
            iv_scale(iv_add(c_odd_primes, err_ml), 3),
            iv_add(iv_add(c_odd_primes, err_cl), iv_add(err_lead, err_w_abel)),
        ),
    )
    need(const_diag[1] * 100 < 720 * S and const_diag[1] * 100 < 740 * S, ("divisor_diag_const_740", const_diag))

    pi2_over_12 = iv_div(iv_mul(pi_iv, pi_iv), iv_int(12))
    l1_rem = iv_div(iv_frac(166, 10), iv_scale(w_r1, 2))
    l1_coeff = iv_add(pi2_over_12, l1_rem)
    need(l1_coeff[1] * 100 < 85 * S, ("divisor_l1_085", l1_coeff))
    need(120 * 85 * 85 == 867 * 1000, "divisor_rem_0867")

    # 2. Regime I (19) with C_diag = 7.40, C_rem = 0.867, D_1 = 1.70*z + 1.10 >= 2.80, W^2/T = e^2.20: <= 9.031 < 9.50.
    e22 = iv_exp_pos(22, 10)
    need(e22[1] * 100 < 903 * S, ("e22_bound", e22))
    need(341 * 1000 - 999 * 34 == 153517 * 2, "divisor_c0_exact_rat")
    need(145 * 11 - 63 * 17 == 262 * 2, "divisor_c1_exact_rat")

    c0_iv = iv_frac(153517, 17000)
    c1_exact = iv_frac(262, 85)
    c2_r1 = iv_mul(iv_frac(867, 1000), e22)
    need(c1_exact[0] * 10000 > 30823 * S and c1_exact[1] * 10000 < 30824 * S, ("divisor_c1_bracket", c1_exact))

    c1_use = c1_exact if c1_override is None else c1_override
    iv_check(c1_use, "divisor_c1_use")

    d1_0 = iv_frac(28, 10)
    d1_0_sq = iv_mul(d1_0, d1_0)
    beta_r1_at_1 = iv_sub(iv_add(c0_iv, iv_div(c2_r1, d1_0_sq)), iv_div(c1_use, d1_0))
    beta_r1_max = (min(c0_iv[0], beta_r1_at_1[0]), max(c0_iv[1], beta_r1_at_1[1]))
    need(beta_r1_max[1] * 1000 < 9031 * S and beta_r1_max[1] * 100 < 950 * S, ("beta_regime1_9031", beta_r1_max))

    # 3. Regime II near (D_1 = 4.0h + 0.8 >= 4.80) and far (D_1 = 3.25h + 0.8 >= 4.05) with exact C_diag = 7.40, C_rem = 0.867:
    #    Near: log(T/W) = 5*D_1 - 4.8 => c_1 = 7.4 - 4.8 = 2.6 = 26/10; beta_near <= 6.230 < 6.32.
    #    Far:  log(T/W) = (79/13)*D_1 - 368/65 => c_1 = 7.4 - 368/65 = 113/65 = 226/130; beta_far <= 7.270 < 7.50.
    need(74 - 48 == 26, "divisor_r2n_c1_exact_26_10")
    need(74 * 13 - 368 * 2 == 226, "divisor_r2f_c1_exact_226_130")
    e16 = iv_exp_pos(16, 10)
    c_e16 = iv_mul(iv_frac(867, 1000), e16)

    d1_r2n = iv_frac(48, 10)
    c1_r2n = iv_frac(26, 10) if c1_r2n_override is None else c1_r2n_override
    iv_check(c1_r2n, "divisor_c1_r2n")
    beta_r2_near = iv_add(
        iv_add(iv_frac(5501, 1000), iv_div(c1_r2n, d1_r2n)),
        iv_div(c_e16, iv_mul(d1_r2n, d1_r2n)),
    )
    need(
        beta_r2_near[1] * 1000 < 6230 * S and beta_r2_near[1] * 100 < 632 * S,
        ("beta_regime2_near_6230", beta_r2_near),
    )

    d1_r2f = iv_frac(405, 100)
    c0_r2f = iv_add(iv_frac(79, 13), iv_frac(501, 1000))
    c1_r2f = iv_frac(226, 130) if c1_r2f_override is None else c1_r2f_override
    iv_check(c1_r2f, "divisor_c1_r2f")
    beta_r2_far = iv_add(
        iv_add(c0_r2f, iv_div(c1_r2f, d1_r2f)),
        iv_div(c_e16, iv_mul(d1_r2f, d1_r2f)),
    )
    need(
        beta_r2_far[1] * 1000 < 7270 * S and beta_r2_far[1] * 100 < 750 * S,
        ("beta_regime2_far_7270", beta_r2_far),
    )

    return {
        "c0_iv": c0_iv,
        "c1_iv": c1_use,
        "beta_r1": beta_r1_max,
        "beta_r2_near": beta_r2_near,
        "beta_r2_far": beta_r2_far,
    }


def verify_restoration_bound(
    e_iv,
    r_maj=R_MAJ,
    a_coeff_override=None,
    b_coeff_override=None,
    cap_num=15,
    cap_den=1000,
):
    """Primorial totient bound + dyadic restoration: 5.808 + 0.104j -> exact 722512/1000 -> 0.014595 < 0.015."""
    iv_check(e_iv, "restore_e_iv")
    l2_iv = iv_log_int(2)

    primorial_7, phi_prim_7 = 510510, 92160
    primorial_8, phi_prim_8 = 9699690, 1658880
    need(primorial_7 * 100 < 554 * phi_prim_7, "primorial_7_554")
    e16_iv = iv_exp_pos(16, 1)
    need(primorial_8 * S > e16_iv[1], ("primorial_8_gt_e16", primorial_8, e16_iv))
    need(primorial_8 * 100 < 585 * phi_prim_8, "primorial_8_585")
    need(primorial_8 * 3 < 22 * phi_prim_8, "primorial_8_inv_base")
    log_p8_r = iv_log_frac(primorial_8, r_maj)
    need(log_p8_r[0] * 100 > 388 * S, ("primorial_log_p8_R", log_p8_r))
    need(
        iv_frac(primorial_8, phi_prim_8)[1] < iv_add(iv_frac(56, 10), iv_mul(iv_frac(15, 100), log_p8_r))[0],
        "primorial_8_base_case",
    )
    need(iv_mul(iv_frac(15, 100), iv_log_int(23))[0] * 3 > S, "primorial_inductive_step")

    a_exact = iv_add(iv_frac(56, 10), iv_mul(iv_frac(30, 100), l2_iv))
    b_exact = iv_mul(iv_frac(15, 100), l2_iv)
    need(a_exact[0] * 10000 > 58079 * S and a_exact[1] * 1000 < 5808 * S, ("restore_a_exact_5808", a_exact))
    need(b_exact[0] * 10000 > 1039 * S and b_exact[1] * 1000 < 104 * S, ("restore_b_exact_0104", b_exact))

    a_use = iv_frac(5808, 1000) if a_coeff_override is None else a_coeff_override
    b_use = iv_frac(104, 1000) if b_coeff_override is None else b_coeff_override
    iv_check(a_use, "restore_a_use")
    iv_check(b_use, "restore_b_use")
    need(a_use[0] >= a_exact[1], ("restore_a_coeff_too_small", a_use, a_exact))
    need(b_use[0] >= b_exact[1], ("restore_b_coeff_too_small", b_use, b_exact))

    # Exact closed-form series sum: sum_{j >= 0} 2^(-j)*(5.808 + 0.104*j)*(58 + 3*j) = 722512/1000 = 722.512.
    need(5808 * 58 * 2 + (5808 * 3 + 104 * 58) * 2 + 104 * 3 * 6 == 722512, "restore_exact_722512")
    rest_sum_use = iv_add(iv_scale(a_use, 122), iv_scale(b_use, 134))
    if a_coeff_override is None and b_coeff_override is None:
        iv_verify_rational(rest_sum_use, 722512, 1000, "restore_series_722512")

    sqrt_28_e = iv_sqrt(iv_div(iv_frac(28, 10), e_iv))
    need(sqrt_28_e[1] < 2 * S, ("restore_sqrt_28_E", sqrt_28_e))
    rest_cost = iv_div(iv_mul(iv_frac(404, 100), rest_sum_use), iv_int(r_maj))
    need(rest_cost[1] * 10**6 < 14595 * S, ("restore_cost_0014595", rest_cost))
    need(rest_cost[1] * cap_den < cap_num * S, ("restore_cost_cap", rest_cost))
    return {"a_exact": a_exact, "b_exact": b_exact, "rest_sum": rest_sum_use, "rest_cost": rest_cost}


# ---------------------------------------------------------------------------
# 8. Exact Euler products and case-by-case checks for C_{1/2}(z) and C_{2/5}(z')
# ---------------------------------------------------------------------------

def _c_p_iv(p):
    lp = iv_log_int(p)
    return (lp[0] // (p - 1), up(lp[1], p - 1))


def _F_p_half(p):
    yp = iv_div((S, S), iv_sqrt(iv_int(p)))
    return iv_div(iv_int(p), iv_add(iv_int(p - 1), yp))


def verify_omega7_minimal_cd(c_half_ctx, c_d_min_override=None, r_maj=R_MAJ, gamma_iv=None):
    """Exhaustive check of all 5 even squarefree D < 4.4*R with omega(D) = 7 (min c_D in [2.542927, 2.542928] at D = 870870)."""
    if gamma_iv is None:
        gamma_iv = iv_euler_gamma()
    d_max = (44 * r_maj) // 10  # 880000
    need(2 * 5 * 7 * 11 * 13 * 17 * 19 >= d_max, "omega7_must_div_3")
    need(2 * 3 * 7 * 11 * 13 * 17 * 19 >= d_max, "omega7_must_div_5")
    need(2 * 3 * 5 * 11 * 13 * 17 * 19 >= d_max, "omega7_must_div_7")
    need(2 * 3 * 5 * 7 * 13 * 17 * 19 >= d_max, "omega7_must_div_11")
    need(2310 * 13 * 31 >= d_max, "omega7_p7_lt_31")

    ps_cand = [p for p in primes_up_to(40) if p >= 13]
    omega7_list = []
    for idx_i in range(len(ps_cand)):
        q_small = ps_cand[idx_i]
        for idx_j in range(idx_i + 1, len(ps_cand)):
            q_large = ps_cand[idx_j]
            d_val = 2310 * q_small * q_large
            if d_val < d_max:
                omega7_list.append((d_val, (2, 3, 5, 7, 11, q_small, q_large)))
    omega7_list.sort()
    need(len(omega7_list) == 5, ("omega7_exact_5_candidates", len(omega7_list)))
    need(omega7_list[-1][0] == 870870, ("omega7_largest_870870", omega7_list[-1][0]))

    c_star = c_half_ctx["c_star_half"]
    l_q_over_r = c_half_ctx["l_q_over_r"]
    h_at_r = c_half_ctx["h_at_r"]
    c_half_1 = c_half_ctx["c_half_at_1"]
    h_22r = iv_div(h_at_r, iv_frac(22, 10))
    l_22 = iv_log_frac(22, 10)

    min_c_d_iv = None
    min_c_d_val = None
    all_c_ds = []
    for d_val, facs in omega7_list:
        c_d = (0, 0)
        num_d = c_star
        phi_d = 1
        for p in facs:
            c_d = iv_add(c_d, _c_p_iv(p))
            num_d = iv_mul(num_d, _F_p_half(p))
            phi_d *= p - 1
        a_d_iv = iv_frac(d_val, phi_d)
        all_c_ds.append((d_val, c_d))

        if min_c_d_iv is None or c_d[0] < min_c_d_iv[0]:
            min_c_d_iv = c_d
            min_c_d_val = d_val

        # Exact derivative monotonicity check on [D/2, 2.2*R]: D(2.2*R) > 2*(1 + E_D(2.2*R)).
        err_22r = iv_div(iv_mul(iv_frac(60 * 128, 100), a_d_iv), h_22r)
        den_22r = iv_add(iv_sub(iv_add(iv_sub(l_q_over_r, l_22), gamma_iv), err_22r), c_d)
        rhs_mono = iv_scale(iv_add((S, S), err_22r), 2)
        need(den_22r[0] > rhs_mono[1], ("omega7_monotone_h", d_val, den_22r, rhs_mono))

        # Evaluate at left endpoint h_min = D/2 (valid for all z >= 1 via num < 5.95 and ratio < 5.95/9.78):
        h_min = d_val // 2
        h_min_s = iv_div(h_at_r, iv_frac(h_min, r_maj))
        err_min = iv_div(iv_mul(iv_frac(60 * 128, 100), a_d_iv), h_min_s)
        den_min = iv_add(iv_sub(iv_add(iv_sub(l_q_over_r, iv_log_frac(h_min, r_maj)), gamma_iv), err_min), c_d)
        num_min = iv_div(num_d, iv_sqrt(iv_frac(h_min, r_maj)))
        need(num_min[1] < c_half_ctx["numerator"][0], ("omega7_num_lt_595", d_val, num_min))
        need(iv_div(num_min, den_min)[1] < c_half_1[0], ("omega7_ratio", d_val, num_min, den_min))

    need(min_c_d_val == 870870, ("omega7_min_at_870870", min_c_d_val))
    for d_val, c_d in all_c_ds:
        if d_val != min_c_d_val:
            need(min_c_d_iv[1] < c_d[0], ("omega7_strict_min_870870", d_val, min_c_d_iv, c_d))
    need(
        min_c_d_iv[0] * 10**5 > 254292 * S and min_c_d_iv[1] * 10**5 < 254294 * S,
        ("omega7_min_c_D_254293", min_c_d_iv),
    )
    need(min_c_d_iv[0] * 100 > 254 * S, ("omega7_min_c_D_gt_254", min_c_d_iv))
    if c_d_min_override is not None:
        iv_check(c_d_min_override, "omega7_c_d_min_override")
        need(c_d_min_override[1] <= min_c_d_iv[0], ("omega7_c_D_min_violation", c_d_min_override, min_c_d_iv))
    return {"min_c_d_D": min_c_d_val, "min_c_d_iv": min_c_d_iv}


def case_b_rows(label):
    """Read the actual printed cells. Keep exact fractions and the three jumps."""
    tex = Path(__file__).resolve().parents[1].joinpath("paper", "main.tex").read_text(encoding="utf-8")
    body = tex.split(r"\label{tab:caseB_" + label + "}")[1].split(r"\bottomrule")[0]
    rows = {}
    for line in body.split(r"\midrule")[1].strip().splitlines():
        cells = line.strip().rstrip("\\").replace("$", "").split("&")
        d = int(cells[0])
        need(d not in rows and len(cells) == 11, ("table_shape", label, d))
        rows[d] = [tuple(map(int, cell.split(","))) if "," in cell else F(cell.strip())
                   for cell in cells[1:]]
    need(sorted(rows) == [2, 6, 10, 14, 30, 42, 70, 210], ("table_classes", label))
    return rows


def check_case_b_row(d, row, prefix, upper, num, den):
    """Check exact columns, directed bounds and the ratio before display rounding."""
    need(row[:len(prefix)] == prefix, ("table_exact", d))
    ratio = iv_div(num, den)
    need(len(prefix)+len(upper)+3 == len(row), ("table_columns", d))
    for bound, interval in zip(row[len(prefix):-2] + [row[-1]], upper + [num, ratio]):
        need(interval[1] <= bound*S, ("table_upper", d, bound, interval))
    need(row[-2]*S <= den[0] <= den[1] < (row[-2] + F(1, 10000))*S,
         ("table_den", d, row[-2], den))
    return ratio


def verify_c_half(r_maj=R_MAJ, gamma_iv=None, plant=False):
    """Euler product and complete Case (A1), (A2) (exhaustive omega=7), and (B) (K = 4*2^{omega(d)-1}) for C_{1/2}."""
    if gamma_iv is None:
        gamma_iv = iv_euler_gamma()
    primes_47 = primes_up_to(47)
    two_r = 2 * r_maj

    z32 = (0, 0)
    for n in range(1, 11):
        rn = iv_sqrt(iv_int(n))
        z32 = iv_add(z32, iv_div((S, S), iv_scale(rn, n)))
    z32 = iv_add(z32, iv_div(iv_int(2), iv_sqrt(iv_frac(21, 2))))
    need(z32[1] * 100 < 262 * S, ("zeta_3_2", z32))

    # Tail past 47: exp((48/47)*(2/3)*47^(-3/2)) < 376/375.
    tail_47_arg = iv_div(iv_mul(iv_frac(32, 47), (S, S)), iv_scale(iv_sqrt(iv_int(47)), 47))
    need(iv_exp_pos(tail_47_arg[1], S)[1] < iv_frac(376, 375)[0], ("c_half_tail_376_375", tail_47_arg))

    corr = (S, S)
    for p in primes_47:
        yp = iv_div((S, S), iv_sqrt(iv_int(p)))
        one_m_yp = iv_sub((S, S), yp)
        fac = iv_add((S, S), iv_div(iv_mul(yp, one_m_yp), iv_int(p * (p - 1))))
        corr = iv_mul(corr, fac)
    tail_exp = tail_47_arg
    corr = iv_mul(corr, iv_exp_pos(tail_exp[1], S))
    c_star = iv_mul(z32, corr)
    need(c_star[1] * 100 < 308 * S, ("C_star_half", c_star))

    neigh = [3, 5, 7, 11, 13, 17, 19, 23, 29]
    for i in range(len(neigh) - 1):
        s_p, q_p = neigh[i], neigh[i + 1]
        lhs = iv_div(_F_p_half(s_p), _F_p_half(q_p))
        rhs = iv_add((S, S), iv_div(iv_sub(_c_p_iv(s_p), _c_p_iv(q_p)), iv_int(7)))
        need(lhs[0] > rhs[1], ("neighbor_F_half", s_p, q_p, lhs, rhs))
    lhs_31 = iv_div(_F_p_half(13), _F_p_half(31))
    rhs_31 = iv_add((S, S), iv_div(_c_p_iv(13), iv_int(7)))
    need(lhs_31[0] > rhs_31[1], ("neighbor_13_31_half", lhs_31, rhs_31))

    slope = iv_frac(41828, 2000)
    l_q = iv_sub(slope, iv_div(iv_log_int(32), iv_int(2)))
    l_r = iv_log_int(r_maj)
    l_q_over_r = iv_sub(l_q, l_r)
    h_at_r = iv_exp_pos_iv(l_q_over_r)
    need(h_at_r[0] > 1069 * S, ("H_at_R_r1", h_at_r))
    need(l_q[0] - 16 * S > iv_log_int(24)[1], ("H_at_B1_gt_24", l_q))
    numerator, base = iv_frac(595, 100), iv_frac(978, 100)
    need(slope[0] > base[1], "z_times_half_decreasing")
    c_half_1 = iv_div(numerator, base)

    num_w6 = c_star
    for p in [2, 3, 5, 7, 11, 13]:
        num_w6 = iv_mul(num_w6, _F_p_half(p))
    need(num_w6[1] * 100 < 588 * S, ("case_A2_num_w6", num_w6))
    num_w7 = iv_mul(num_w6, _F_p_half(17))
    need(num_w7[1] * 100 < 614 * S, ("case_A_num_w7", num_w7))
    num_w8 = iv_mul(num_w7, _F_p_half(19))
    need(num_w8[1] * 100 < 640 * S, ("case_A_num_w8", num_w8))

    # Case (A1): 2.2*R <= h <= e^16 (omega(D) = 8 has exact left-endpoint denom > 4.85 and < 4.86).
    r_a1_w8_num = iv_mul(num_w8, iv_sqrt(iv_frac(r_maj, 4849845)))
    g_h_w8 = iv_add(iv_sub(l_q, iv_log_int(4849845)), iv_frac(107, 100))
    need(g_h_w8[0] * 100 > 485 * S and g_h_w8[1] * 100 < 486 * S, ("omega8_den_485", g_h_w8))
    need(r_a1_w8_num[1] * 100 < 131 * S and r_a1_w8_num[1] < numerator[0], ("case_A1_w8_num", r_a1_w8_num))
    need(iv_div(r_a1_w8_num, g_h_w8)[1] < c_half_1[0], ("case_A1_w8", r_a1_w8_num, g_h_w8))

    r_a1_w7_num = iv_div(num_w7, iv_sqrt(iv_frac(22, 10)))
    g_h_22r = iv_add(iv_sub(l_q_over_r, iv_log_frac(22, 10)), iv_frac(107, 100))
    need(g_h_22r[0] * 100 > 725 * S, ("case_A1_den_725", g_h_22r))
    need(r_a1_w7_num[1] < numerator[0] and iv_div(r_a1_w7_num, g_h_22r)[1] < c_half_1[0], ("case_A1_w7", r_a1_w7_num, g_h_22r))

    # Case (A2): R <= h < 2.2*R (omega(D) <= 6 monotonicity + neighbor replacement -> peak at D = 30030):
    a6_iv = iv_frac(30030, 5760)
    h_22r = iv_div(h_at_r, iv_frac(22, 10))
    err_w6_22r = iv_div(iv_mul(iv_frac(60 * 64, 100), a6_iv), h_22r)
    b_min_half = iv_add(iv_sub(iv_add(iv_sub(l_q_over_r, iv_log_frac(22, 10)), gamma_iv), err_w6_22r), iv_log_int(2))
    need(b_min_half[0] > 7 * S and b_min_half[0] > iv_scale(iv_add((S, S), err_w6_22r), 2)[1], ("case_A2_w6_monotone", b_min_half))

    c_30030 = (0, 0)
    for p in [2, 3, 5, 7, 11, 13]:
        c_30030 = iv_add(c_30030, _c_p_iv(p))
    err_w6_r = iv_div(iv_mul(iv_frac(60 * 64, 100), a6_iv), h_at_r)
    c_base_r1 = iv_sub(iv_add(l_q_over_r, gamma_iv), err_w6_r)
    need(c_base_r1[0] * 100 > 736 * S, ("case_A2_c_base_736", c_base_r1))
    den_30030 = iv_add(c_base_r1, c_30030)
    need(den_30030[0] * 1000 > 9782 * S and iv_div(num_w6, den_30030)[1] < c_half_1[0], ("case_A2_30030", num_w6, den_30030))

    c_half_ctx = {
        "z32": z32,
        "c_star_half": c_star,
        "num_w6": num_w6,
        "l_q_over_r": l_q_over_r,
        "h_at_r": h_at_r,
        "c_half_at_1": c_half_1,
        "numerator": numerator,
        "base": base,
        "slope": slope,
    }
    omega7_res = verify_omega7_minimal_cd(c_half_ctx, r_maj=r_maj, gamma_iv=gamma_iv)
    c_half_ctx["omega7"] = omega7_res

    # Case (B): D/2 <= h <= R across all 8 coprimality classes d | 210 with exact K = 4 * 2^{omega(d) - 1}:
    g_mv_r1 = iv_add(l_q_over_r, iv_frac(107, 100))
    need(g_mv_r1[0] * 100 > 804 * S, ("case_B_g_mv_804", g_mv_r1))
    need(iv_exp_pos(1, 94)[1] < iv_frac(94, 93)[0], "case_B_tail_94_93")
    rows = case_b_rows("half")
    if plant:
        rows[6][-2] += F(1, 10000)
    ratios = []
    extra_ps = [11, 13, 17, 19, 23, 29, 31]
    for d in [2, 6, 10, 14, 30, 42, 70, 210]:
        d_star = d
        for p in extra_ps:
            if d_star * p <= two_r:
                d_star *= p
        d_facs = [p for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] if d_star % p == 0]
        a_num_int = 1
        a_den_int = 1
        for p in d_facs:
            a_num_int *= p
            a_den_int *= p - 1
        a_iv = iv_frac(a_num_int, a_den_int)

        d_small = [p for p in [2, 3, 5, 7] if d % p == 0]
        w_iv = iv_frac(262, 100)
        c_d = (0, 0)
        phi_n = 1
        phi_d = 1
        for p in d_small:
            p32_inv = iv_div((S, S), iv_scale(iv_sqrt(iv_int(p)), p))
            w_iv = iv_mul(w_iv, iv_sub((S, S), p32_inv))
            c_d = iv_add(c_d, _c_p_iv(p))
            phi_n *= p - 1
            phi_d *= p

        j_p = next(p for p in [2, 3, 5, 7, 11] if d % p != 0)
        e_d = 1 << (len(d_small) - 1)
        k_cut = 4 * e_d

        u1 = iv_mul(iv_sqrt(iv_int(j_p)), iv_sub(w_iv, (S, S)))
        j32_inv = iv_div((S, S), iv_scale(iv_sqrt(iv_int(j_p)), j_p))
        u2 = iv_mul(iv_sqrt(iv_int(k_cut)), iv_sub(iv_sub(w_iv, (S, S)), j32_inv))
        u3 = iv_add(iv_frac(2 * phi_n, phi_d), iv_frac(1, 4))
        u_iv = (max(u1[0], u2[0], u3[0]), max(u1[1], u2[1], u3[1]))

        p_iv = iv_frac(94, 93)
        for p in primes_47:
            if d % p != 0:
                p_iv = iv_mul(p_iv, iv_frac(p * (p - 1) + 1, p * (p - 1)))
        pm1 = iv_sub(p_iv, (S, S))
        need(u_iv[1] <= w_iv[0], ("half_U_le_W", d))
        num_b = iv_mul(a_iv, iv_add(u_iv, iv_mul(pm1, w_iv)))
        den_b = iv_add(iv_frac(736, 100), c_d)
        need(den_b[0] > iv_frac(804, 100)[1], ("half_den_branch", d))
        ratio = check_case_b_row(d, rows[d], [j_p, k_cut, d_star],
                                 [a_iv, w_iv, u_iv, pm1], num_b, den_b)
        ratios.append(ratio)
        ratio_b_hi = ratio[1]
        need(ratio_b_hi < c_half_1[0], ("case_B_half", d, ratio_b_hi, c_half_1[0]))
        need(num_b[1] < numerator[0], ("case_B_half_num_lt_595", d, num_b))
    need(max(r[0] for r in ratios)*10**8 > 58609817*S and
         max(r[1] for r in ratios)*10**8 < 58609818*S, "half_table_max")

    return c_half_ctx


def verify_c25_tail_bound(r_maj, c_star_iv, a_e17_iv, den_tail_iv, pow25_override=None):
    """Exact outward bracket of (R / e^17)^(2/5) ~ 0.14696 and unbounded tail 0.369464 < 0.385."""
    e17 = iv_exp_pos(17, 1)
    pow25_true_lo = iv_fifth_sq(r_maj * S, e17[1])[0]
    pow25_true_hi = iv_fifth_sq(r_maj * S, e17[0])[1]
    pow25 = (pow25_true_lo, pow25_true_hi) if pow25_override is None else pow25_override
    iv_check(pow25, "c25_pow25")

    need(pow25[1] >= pow25_true_hi, ("c25_tail_double_scale_defect", pow25, pow25_true_hi))
    need(pow25[0] <= pow25_true_lo, ("c25_tail_not_outward_lower", pow25, pow25_true_lo))
    need(pow25[0] * 10000 > 1469 * S and pow25[1] * 10000 < 1471 * S, ("c25_pow25_01470", pow25))

    tail_ref = iv_div(
        iv_mul(iv_mul(iv_frac(364, 100), iv_frac(643, 100)), pow25),
        iv_frac(931, 100),
    )
    need(tail_ref[0] * 10**6 > 369460 * S and tail_ref[1] * 10**6 < 369470 * S, ("c25_tail_ref_0369464", tail_ref))
    need(tail_ref[1] * 1000 < 385 * S, ("c25_tail_ref_cap", tail_ref))

    tail_r2 = iv_div(iv_mul(iv_mul(c_star_iv, a_e17_iv), pow25), den_tail_iv)
    need(tail_r2[1] * 1000 < 385 * S, ("c25_tail_ratio", tail_r2))
    return {"pow25": pow25, "tail_ref": tail_ref, "tail_r2": tail_r2}


def verify_c_two_fifths(r_maj=R_MAJ, l2_start_num=55212, l2_start_den=1000, gamma_iv=None):
    """Complete C_{2/5}(z') <= 0.385/z' verification: Euler products, Case A, Case B (8 classes, exact B_d), e^17 tail."""
    if gamma_iv is None:
        gamma_iv = iv_euler_gamma()
    primes_47 = primes_up_to(47)
    two_r = 2 * r_maj
    cap_c25 = iv_frac(385, 1000)

    z75 = (0, 0)
    for n in range(1, 11):
        n25 = iv_fifth_sq(n, 1)
        z75 = iv_add(z75, iv_div((S, S), iv_scale(n25, n)))
    z75 = iv_add(z75, iv_div(iv_frac(5, 2), iv_fifth_sq(21, 2)))
    need(z75[1] * 100 < 311 * S, ("zeta_7_5", z75))

    corr = (S, S)
    for p in primes_47:
        yp = iv_div((S, S), iv_fifth_sq(p, 1))
        one_m_yp = iv_sub((S, S), yp)
        fac = iv_add((S, S), iv_div(iv_mul(yp, one_m_yp), iv_int(p * (p - 1))))
        corr = iv_mul(corr, fac)
    tail_exp = iv_div(iv_frac(48*5, 47*7), iv_scale(iv_fifth_sq(47, 1), 47))
    corr = iv_mul(corr, iv_exp_pos(tail_exp[1], S))
    c_star = iv_mul(z75, corr)
    need(c_star[1] * 100000 < 361988 * S, ("C_star_2_5", c_star))

    def F_p_25(p):
        yp = iv_div((S, S), iv_fifth_sq(p, 1))
        return iv_div(iv_int(p), iv_add(iv_int(p - 1), yp))

    l2_half = iv_frac(l2_start_num, 2 * l2_start_den)
    l_q2 = iv_sub(l2_half, iv_div(iv_log_int(32), iv_int(2)))
    l_r = iv_log_int(r_maj)
    l_q2_over_r = iv_sub(l_q2, l_r)
    l_h_e17 = iv_sub(l_q2, iv_int(17))
    h_e17 = iv_exp_pos_iv(l_h_e17)
    need(h_e17[0] > 7130 * S, ("H_at_e17_gt_7130", h_e17))

    a8_iv = iv_frac(9699690, 1658880)
    err_r2 = iv_div(iv_mul(iv_frac(60 * 256, 100), a8_iv), h_e17)
    need(err_r2[1] * 1000 < 132 * S, ("harmonic_err_r2_0132", err_r2))
    c_base_r2 = iv_sub(iv_add(l_q2_over_r, gamma_iv), err_r2)
    need(c_base_r2[0] * 100 > 1410 * S, ("B_D_R_base_1410", c_base_r2))

    # Neighbor replacement checks for F_p^(2/5) at b = 14.0 (and b = 9.0):
    b_min_25 = iv_add(iv_sub(iv_add(l_h_e17, gamma_iv), err_r2), iv_log_int(2))
    need(b_min_25[0] > 9 * S, ("c25_b_min_gt_9", b_min_25))
    neigh = [3, 5, 7, 11, 13, 17, 19, 23, 29]
    for i in range(len(neigh) - 1):
        s_p, q_p = neigh[i], neigh[i + 1]
        lhs = iv_div(F_p_25(s_p), F_p_25(q_p))
        rhs = iv_add((S, S), iv_div(iv_sub(_c_p_iv(s_p), _c_p_iv(q_p)), iv_int(9)))
        need(lhs[0] > rhs[1], ("neighbor_F_25", s_p, q_p, lhs, rhs))
    lhs_31 = iv_div(F_p_25(13), F_p_25(31))
    rhs_31 = iv_add((S, S), iv_div(_c_p_iv(13), iv_int(9)))
    need(lhs_31[0] > rhs_31[1], ("neighbor_13_31_25", lhs_31, rhs_31))

    # Case (A) on [R, e^17]:
    need(iv_sub(iv_add(l_h_e17, gamma_iv), err_r2)[0] * 10 > 25 * S, "c25_caseA_monotone_h")
    prod_w6 = c_star
    for p in [2, 3, 5, 7, 11, 13]:
        prod_w6 = iv_mul(prod_w6, F_p_25(p))
    prod_w7 = iv_mul(prod_w6, F_p_25(17))
    prod_w8 = iv_mul(prod_w7, F_p_25(19))
    need(
        prod_w6[1] * 1000 < 6236 * S and prod_w7[1] * 1000 < 6495 * S and prod_w8[1] * 1000 < 6741 * S,
        ("c25_caseA_caps", prod_w6, prod_w7, prod_w8),
    )

    c_30030 = (0, 0)
    for p in [2, 3, 5, 7, 11, 13]:
        c_30030 = iv_add(c_30030, _c_p_iv(p))
    den_w6 = iv_add(iv_frac(1410, 100), c_30030)
    need(den_w6[0] * 100 > 1652 * S and den_w6[1] <= l2_half[0], ("c25_caseA_den_w6", den_w6))
    r_case_a_w6 = iv_div(prod_w6, den_w6)
    need(r_case_a_w6[1] * 1000 < 380 * S, ("c25_caseA_w6_ratio", prod_w6, den_w6))

    # omega(D) = 7 on [255255, 2.2*R] (minimal c_D at D = 870870) and [2.2*R, e^17] (all omega <= 8):
    c_870870 = (0, 0)
    for p in [2, 3, 5, 7, 11, 13, 29]:
        c_870870 = iv_add(c_870870, _c_p_iv(p))
    den_w7 = iv_mul(
        iv_fifth_sq(255255, r_maj),
        iv_add(iv_sub(iv_frac(2631, 100), iv_log_int(255255)), c_870870),
    )
    r_case_a_w7 = iv_div(prod_w7, den_w7)
    need(r_case_a_w7[1] < cap_c25[0], ("c25_caseA_w7_ratio", prod_w7, den_w7))
    den_w8_22 = iv_mul(
        iv_fifth_sq(22, 10),
        iv_add(iv_sub(iv_frac(2631, 100), iv_log_int(440000)), _c_p_iv(2)),
    )
    r_case_a_w8 = iv_div(prod_w8, den_w8_22)
    need(r_case_a_w8[1] < cap_c25[0], ("c25_caseA_w8_22R", prod_w8, den_w8_22))
    max_ratio_hi = max(r_case_a_w6[1], r_case_a_w7[1], r_case_a_w8[1])

    # Case (B): D/2 <= h <= R across all 8 coprimality classes d | 210 with exact periodic B_d and bridges at d = 14, 70:
    rows = case_b_rows("twofifths")
    ratios = []
    need(iv_exp_pos(1, 94)[1] < iv_frac(94, 93)[0], "c25_caseB_tail_94_93")
    extra_ps = [11, 13, 17, 19, 23, 29, 31]
    bd_exact = {2: (1, 1), 6: (4, 3), 10: (8, 5), 14: (12, 7), 30: (28, 15), 42: (16, 7), 70: (88, 35), 210: (106, 35)}
    for d in [2, 6, 10, 14, 30, 42, 70, 210]:
        coprimes = [r for r in range(1, d + 1) if gcd(r, d) == 1]
        phi_d = len(coprimes)
        vals = []
        cnt = 0
        for r in coprimes:
            vals.append(cnt * d - phi_d * r)
            cnt += 1
            vals.append(cnt * d - phi_d * r)
        need((max(vals) - min(vals)) * bd_exact[d][1] == bd_exact[d][0] * d, ("c25_Bd_exact", d))

        d_star = d
        for p in extra_ps:
            if d_star * p <= two_r:
                d_star *= p
        a_num_int = 1
        a_den_int = 1
        for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
            if d_star % p == 0:
                a_num_int *= p
                a_den_int *= p - 1
        a_iv = iv_frac(a_num_int, a_den_int)

        w_iv = iv_frac(311, 100)
        c_d = (0, 0)
        for p in [2, 3, 5, 7]:
            if d % p == 0:
                p75_inv = iv_div(iv_fifth_sq(1, p), iv_int(p))
                w_iv = iv_mul(w_iv, iv_sub((S, S), p75_inv))
                c_d = iv_add(c_d, _c_p_iv(p))

        c_gt1 = [n for n in range(2, 30) if gcd(n, d) == 1]
        j_1, k_2, k_3 = c_gt1[0], c_gt1[1], c_gt1[2]
        u1 = iv_mul(iv_fifth_sq(j_1, 1), iv_sub(w_iv, (S, S)))
        j75_inv = iv_div(iv_fifth_sq(1, j_1), iv_int(j_1))
        u2 = iv_mul(iv_fifth_sq(k_2, 1), iv_sub(iv_sub(w_iv, (S, S)), j75_inv))
        u3 = iv_add(iv_frac(5 * phi_d, 2 * d), iv_frac(1, 4))
        candidates = [u1, u2, u3]
        if k_2 * bd_exact[d][1] < 4 * bd_exact[d][0]:
            need(k_3 * bd_exact[d][1] >= 4 * bd_exact[d][0], ("c25_bridge_cut", d))
            k75_inv = iv_div(iv_fifth_sq(1, k_2), iv_int(k_2))
            u_br = iv_mul(iv_fifth_sq(k_3, 1), iv_sub(iv_sub(iv_sub(w_iv, (S, S)), j75_inv), k75_inv))
            candidates.append(u_br)
        u_iv = (max(u[0] for u in candidates), max(u[1] for u in candidates))
        u_hi = u_iv[1]
        need(u_hi <= w_iv[0], ("c25_U_le_W", d, u_hi, w_iv))

        p_iv = iv_frac(94, 93)
        for p in primes_47:
            if d % p != 0:
                p_iv = iv_mul(p_iv, iv_frac(p * (p - 1) + 1, p * (p - 1)))
        num_b = iv_mul(a_iv, iv_add(u_iv, iv_mul(iv_sub(p_iv, (S, S)), w_iv)))
        den_b = iv_add(iv_frac(1410, 100), c_d)
        need(den_b[1] <= l2_half[0], ("c25_caseB_zprime_scale", d, den_b))
        jumps = (j_1, k_2, k_3)
        b_exact = F(*bd_exact[d])
        need(rows[d][3] == b_exact, ("table_B", d))
        ratio = check_case_b_row(d, rows[d], [jumps, d_star],
                                 [a_iv, (b_exact*S,)*2, w_iv, u_iv, p_iv], num_b, den_b)
        ratios.append(ratio)
        ratio_b_hi = ratio[1]
        if ratio_b_hi > max_ratio_hi:
            max_ratio_hi = ratio_b_hi
        need(ratio_b_hi * 10000 < 3775 * S and ratio_b_hi * 1000 < 378 * S, ("c25_caseB_ratio", d, ratio_b_hi))
        if d == 2:
            need(
                num_b[1] * 1000 < 5583 * S and den_b[0] * 1000 > 14793 * S,
                ("c25_caseB_d2_5583_14793", num_b, den_b),
            )
    need(max(r[0] for r in ratios)*10**8 > 37732254*S and
         max(r[1] for r in ratios)*10**8 < 37732255*S, "two_fifths_table_max")

    # Unbounded large-h tail e^17 < h <= e^(17*z'):
    log_2e17_r = iv_sub(iv_add(iv_int(17), iv_log_int(2)), l_r)
    a_e17 = iv_add(iv_frac(56, 10), iv_mul(iv_frac(15, 100), log_2e17_r))
    need(a_e17[1] * 100 < 643 * S, ("c25_A_e17_643", a_e17))
    den_tail_r2 = iv_add(l_h_e17, iv_frac(107, 100))
    need(den_tail_r2[0] * 100 > 931 * S, ("c25_tail_den_931", den_tail_r2))
    need(
        iv_add(iv_div(iv_frac(15, 100), a_e17), iv_div((S, S), den_tail_r2))[1] * 5 < 2 * S,
        "c25_tail_monotone_h",
    )
    tail_res = verify_c25_tail_bound(r_maj, c_star, a_e17, den_tail_r2)
    max_ratio_hi = max(max_ratio_hi, tail_res["tail_r2"][1], tail_res["tail_ref"][1])
    need(max_ratio_hi < cap_c25[0], ("c25_global_max_lt_0385", max_ratio_hi, cap_c25))

    return {
        "z75": z75,
        "c_star_25": c_star,
        "a_e17": a_e17,
        "den_tail_r2": den_tail_r2,
        "cap_c25": cap_c25,
        "max_ratio_hi": max_ratio_hi,
        "tail_res": tail_res,
    }


# ---------------------------------------------------------------------------
# 9. Regime I and Unconditional Uniform Regime II (to Infinity) Verifiers
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RegimeIConfig:
    """Configuration for Regime I (L in [41.828, 55.21296], z = L / 41.828 in [1, 1.32])."""
    l0_num: int = 41828
    l0_den: int = 1000
    z_end_num: int = 132
    z_end_den: int = 100
    steps: int = 64
    k2_m_bound_ppm: int = 218          # Exact (b_0 - 1)/U M-integral <= 0.000218
    k2_y_bound_ppm: int = 92           # Y-term (2A(Y)/Y <= 1.42) <= 0.000092 < 0.000113
    k2_max_bound_ppm: int = 1          # max(M,Y)-term <= 0.000001 < 0.000005
    b_env_ppm: int = 1600              # Consistent envelope B_env = 0.001600 * z * exp(-12.80*(z - 1))
    a_env_ppm: int = 9287              # Consistent envelope A_env = 0.009287 * z^2
    j_env_ppm: int = 210               # Consistent envelope J_env = 0.000210 * z^2
    floor_const_1e5: int = 195         # 0.00195 (>= i_far + mu_b1)
    mu_u_1e5: int = 572                # 0.00572
    mu_r_1e4: int = 24                 # 0.0024
    z_energy_coeff_c: int = 2102       # 21.02 * z
    i_far_1e5: int = 160               # 0.00160
    i_near_1e4: int = 45               # 0.0045
    m_cap_milli: int = 2025            # 2.025


@dataclass(frozen=True)
class RegimeIIConfig:
    """Configuration for unconditional uniform Regime II (all L >= 55.212 to infinity, z' = L / 55.212 >= 1)."""
    l_start_num: int = 55212
    l_start_den: int = 1000
    near_log_v_slope_milli: int = 15212  # Exact lower bound: log V >= 15.212*h + log(1.6)
    far_log_v_slope_milli: int = 15712   # Exact lower bound: log V >= 15.712*h + log(1.6)
    z_energy_coeff_c: int = 2775         # 27.75 * z'
    c25_cap_milli: int = 385             # 0.385 / z'
    near_bilinear_milli: int = 109       # Uniform Near Bilinear <= 0.109 (R/rho)^(2/5)
    near_type1_ppm: int = 1130           # Uniform Near Type I <= 0.001130 (R/rho)^(2/5) << 0.012
    near_proved_milli: int = 111         # Combined Near <= 0.111 (R/rho)^(2/5)
    near_cons_milli: int = 122           # Conservative Near cap 0.122 (R/rho)^(2/5)
    far_proved_1e5: int = 1335           # Uniform Far <= 0.01335 * exp(-6*(z' - 1))
    far_cap_milli: int = 14              # Conservative Far cap 0.014 * exp(-6*(z' - 1))
    mmid_z_milli: int = 199              # 0.199
    m_cap_milli: int = 2025              # 2.025


def verify_regime_overlap(r1_cfg, r2_cfg):
    """Enforce strict zero-gap overlap between Regime I [41.828, 55.21296] and Regime II [55.212, infty)."""
    need(
        r1_cfg.l0_num * r1_cfg.z_end_num * r2_cfg.l_start_den
        > r2_cfg.l_start_num * r1_cfg.l0_den * r1_cfg.z_end_den,
        ("regime1_2_overlap", r1_cfg, r2_cfg),
    )


def verify_regime1_type1_and_bilinear(r_maj=R_MAJ):
    """Verify parity-separated Regime I Type I bounds (<= 0.00054 + 0.00395*(R/rho) near, <= 0.00063 far) and bilinear ratios."""
    # Compressed-parity bilinear and extra-spacing rational constants (1 + 1/30.4 = 314/304 < 1.033 < 1.04):
    need(4 * 135 == 2 * 270, "bilinear_2_7")
    need(4 * (2 * 7 + 40) * 10 < 2 * 155 * 7, "bilinear_15_5")
    need(314 * 1000 < 304 * 1033 and 314 * 100 < 304 * 104, "extra_spacing_104")

    # Regime I Type I parameters at z = 1 and z = 1.32:
    l2_iv = iv_log_int(2)
    log_16 = iv_log_frac(16, 10)
    y1_over_x = iv_div(iv_frac(16, 10), iv_exp_pos(134, 10))
    w_over_x = iv_exp_neg(26228, 1000)
    need(y1_over_x[1] * 10**8 < 243 * S, ("r1_y1_over_x_243e6", y1_over_x))
    # W / Q_1 <= 7.9 * exp(17.1 - 27.328*z) peaks at z = 1 with minimal exponent 27.328 - 17.10 = 10.228:
    need(79 * 8 * S < 10 * iv_exp_pos(10228, 1000)[0], "r1_w_over_q1_lt_1_8")

    # Complete common Y/x annulus floor (I_c, I_a, I_b) + non-nearest tails + unscaled Case 2 central allowance:
    lam_c = iv_frac(122, 100)
    l_1 = iv_frac(41828, 1000)
    log_y1_1 = iv_add(iv_frac(28428, 1000), log_16)
    l_132 = iv_frac(5521296, 100000)
    lw_132 = iv_frac(2024, 100)
    ly1_132 = iv_add(iv_frac(3717296, 100000), log_16)
    rt_244 = iv_sqrt(iv_frac(244, 100))
    rt_924 = iv_sqrt(iv_frac(924, 100))

    floor_ic = iv_mul(iv_mul(lam_c, log_y1_1), iv_mul(iv_scale(rt_244, 4), y1_over_x))
    floor_ia = iv_mul(iv_mul(lam_c, l_1), iv_mul(iv_scale(rt_244, 4), w_over_x))
    floor_ib = iv_mul(lam_c, iv_mul(iv_scale(rt_924, 4), w_over_x))

    # Single-rounding non-nearest tails sum 6*F*C*1.01*(Y/x)^2:
    tail_ic_hi = iv_mul_pow_hi(iv_mul(iv_scale(iv_mul(lam_c, log_y1_1), 6), iv_mul(lam_c, iv_frac(101, 100))), y1_over_x, 2)
    tail_ia_hi = iv_mul_pow_hi(iv_mul(iv_scale(iv_mul(lam_c, l_1), 6), iv_mul(lam_c, iv_frac(101, 100))), w_over_x, 2)
    tail_ib_hi = iv_mul_pow_hi(iv_mul(iv_scale(lam_c, 6), iv_mul(iv_frac(330, 100), iv_frac(101, 100))), w_over_x, 2)
    tails_tot = (0, tail_ic_hi + tail_ia_hi + tail_ib_hi)

    # Case 2 unscaled central hits (largest at z = 1, r = e^16; 8/Q_1 = 63.2*e^-25.828, 8*Y_1/Q_1 = 101.12*e^2.6):
    # For q' > Q1/2 the scaled cost is below 4/(1-2/Q1)+1 < 6.
    q_lower = 2 * 10**10
    need(iv_exp_pos(25828, 1000)[0]*10 > 79*q_lower*S, "case2_Q1_lower")
    need(4*q_lower < 5*(q_lower-2), "case2_transition")
    eight_over_q1 = iv_mul(iv_frac(632, 10), iv_exp_neg(25828, 1000))
    log_8y1_q1 = iv_add(iv_log_frac(632 * 16, 100), iv_frac(26, 10))
    case2_cent = iv_mul(
        iv_mul(lam_c, ly1_132),
        iv_mul(eight_over_q1, iv_add(iv_int(3), iv_scale(log_8y1_q1, 2))),
    )
    need(case2_cent[1] * (10**6) < 1 * S, ("r1_type1_case2_cent_1e6", case2_cent))

    floor_tot = iv_add(iv_add(iv_add(floor_ic, floor_ia), iv_add(floor_ib, tails_tot)), case2_cent)
    need(floor_tot[1] * (10**6) < 540 * S and floor_tot[1] * (10**4) < 10 * S, ("r1_type1_floor_00054", floor_tot))

    # Case 1 (q_min < q' <= Q_1/8) at (z = 1.32, r = R):
    q_min = 197500
    need(q_min * 10000 == 9875 * r_maj, "r1_q_min_exact")
    l_qmin = iv_log_int(q_min)

    # All three first blocks (2x for odd q'), each with its own sqrt(C_f / M_f):
    rt_122 = iv_sqrt(iv_frac(122, 100))
    rt_462 = iv_sqrt(iv_frac(462, 100))
    rt_cv1_mv1 = iv_sqrt(iv_frac(330, 140))
    den_c1 = 632 * (r_maj // 10)
    den_c2 = 79 * (r_maj // 10)
    l_den_c1 = iv_log_int(den_c1)

    log_k0_c1_c = iv_sub(iv_add(iv_log_iv(iv_scale(rt_122, 4)), ly1_132), l_den_c1)
    log_k0_c1_a = iv_sub(iv_add(iv_log_iv(iv_scale(rt_122, 4)), lw_132), l_den_c1)
    log_k0_c1_b = iv_sub(iv_add(iv_log_iv(iv_scale(rt_cv1_mv1, 4)), lw_132), l_den_c1)
    fb_c1_c = iv_div(
        iv_mul(iv_mul(iv_scale(lam_c, 2), ly1_132), iv_mul(iv_scale(rt_122, 2), iv_add(iv_frac(11, 3), log_k0_c1_c))),
        iv_int(den_c1),
    )
    fb_c1_a = iv_div(
        iv_mul(iv_mul(iv_scale(lam_c, 2), l_132), iv_mul(iv_scale(rt_122, 2), iv_add(iv_frac(11, 3), log_k0_c1_a))),
        iv_int(den_c1),
    )
    fb_c1_b = iv_div(
        iv_mul(iv_scale(lam_c, 2), iv_mul(iv_scale(rt_462, 2), iv_add(iv_frac(11, 3), log_k0_c1_b))),
        iv_int(den_c1),
    )
    fb_c1_tot = iv_add(iv_add(fb_c1_c, fb_c1_a), fb_c1_b)
    need(fb_c1_tot[1] * (10**6) < 646 * S, ("r1_type1_fb_c1_000646", fb_c1_tot))

    # Parity-separated decreasing-integral central bounds (even p=1, nu0=0; odd p=2, nu0=1):
    one_plus_l2 = iv_add((S, S), l2_iv)
    cent_c1_hi = 0
    for p_par, nu0 in ((1, 0), (2, 1)):
        l_t = iv_log_int(p_par * q_min)
        b_par = iv_sub(lw_132, l_t)
        c_par = iv_sub(ly1_132, l_t)
        ia_par_in = iv_sub(
            iv_add(
                iv_scale(iv_sub(l_132, l_qmin), nu0),
                iv_mul(iv_sub(l_132, l_t), iv_add((S, S), b_par)),
            ),
            iv_div(iv_mul(b_par, b_par), iv_int(2)),
        )
        ia_par = iv_div(iv_mul(lam_c, ia_par_in), iv_int(2 * q_min))
        ib_par = iv_div(
            iv_mul(iv_mul(lam_c, iv_frac(14, 10)), iv_add(iv_int(nu0 + 1), b_par)),
            iv_int(2 * q_min),
        )
        ic_par_in = iv_add(
            iv_add(iv_scale(l_qmin, nu0), iv_mul(l_t, iv_add((S, S), c_par))),
            iv_add(iv_div(iv_mul(c_par, c_par), iv_int(2)), one_plus_l2),
        )
        ic_par = iv_div(iv_mul(lam_c, ic_par_in), iv_int(2 * q_min))
        need(ia_par[1] * (10**5) < 115 * S, ("r1_type1_ia_cent", p_par, ia_par))
        need(ib_par[1] * (10**6) < 41 * S, ("r1_type1_ib_cent", p_par, ib_par))
        need(ic_par[1] * (10**5) < 202 * S, ("r1_type1_ic_cent", p_par, ic_par))
        cent_par = iv_add(iv_add(ia_par, ib_par), ic_par)
        if cent_par[1] > cent_c1_hi:
            cent_c1_hi = cent_par[1]

    case1_r_hi = fb_c1_tot[1] + cent_c1_hi
    need(case1_r_hi * (10**5) < 395 * S and case1_r_hi * (10**4) < 45 * S, ("r1_type1_case1_r", case1_r_hi))

    # Case 2 (Q_1/8 < q' <= Q_1): separate I_c, I_a, I_b first blocks + single transition-block annulus:
    l8_iv = iv_scale(l2_iv, 3)
    log_k0_c2_c = iv_add(log_k0_c1_c, l8_iv)
    log_k0_c2_a = iv_add(log_k0_c1_a, l8_iv)
    log_k0_c2_b = iv_add(log_k0_c1_b, l8_iv)
    fb_c2_c = iv_div(
        iv_mul(iv_mul(lam_c, ly1_132), iv_mul(iv_scale(rt_122, 2), iv_add(iv_frac(11, 3), log_k0_c2_c))),
        iv_int(den_c2),
    )
    fb_c2_a = iv_div(
        iv_mul(iv_mul(lam_c, l_132), iv_mul(iv_scale(rt_122, 2), iv_add(iv_frac(11, 3), log_k0_c2_a))),
        iv_int(den_c2),
    )
    fb_c2_b = iv_div(
        iv_mul(lam_c, iv_mul(iv_scale(rt_462, 2), iv_add(iv_frac(11, 3), log_k0_c2_b))),
        iv_int(den_c2),
    )
    fb_c2_tot = iv_add(iv_add(fb_c2_c, fb_c2_a), fb_c2_b)
    need(fb_c2_tot[1] * (10**5) < 292 * S, ("r1_type1_fb_c2_00292", fb_c2_tot))
    ann_c2 = iv_div(
        iv_mul(iv_mul(lam_c, ly1_132), iv_scale(rt_244, 4)),
        iv_int(den_c2),
    )
    need(ann_c2[1] * (10**6) < 182 * S, ("r1_type1_ann_c2_000182", ann_c2))
    case2_r_hi = fb_c2_tot[1] + ann_c2[1]
    need(case2_r_hi * (10**5) < 330 * S and case2_r_hi * (10**4) < 45 * S, ("r1_type1_case2_r", case2_r_hi))

    # Far bound at r = e^16:
    near_r_hi = max(case1_r_hi, case2_r_hi)
    far_t1 = iv_add(floor_tot, iv_mul((0, near_r_hi), iv_div(iv_int(r_maj), iv_exp_pos(16, 1))))
    need(far_t1[1] * (10**5) < 63 * S and far_t1[1] * (10**4) < 15 * S, ("r1_type1_far_00063", far_t1))
    return {"floor_1": floor_tot, "near_r_hi": near_r_hi, "far_t1": far_t1}


def verify_regime1_k2_bound(
    r1_cfg,
    scale,
    ms_info,
    r1_t1_info,
    r_maj=R_MAJ,
    k2_m_bound_override=None,
):
    """Exact (b_0 - 1)/U Regime I M-integral at exp(41.828)/exp(20.914), Y/max terms, and propagated Type I bounds."""
    log_16 = iv_log_frac(16, 10)
    a0_1 = iv_add(iv_frac(12828, 1000), log_16)
    b0_1 = iv_add(iv_frac(29028, 1000), log_16)
    u_1 = iv_exp_pos(1280, 100)
    v_1 = iv_mul(iv_frac(16, 10), iv_exp_pos(12828, 1000))
    b1_iv = iv_exp_pos(16, 1)

    # Exact (b_0 - 1)/U integral maximized at z = 1.32, using exact exp(41.828) when factoring out z*exp(-12.80*(z - 1)):
    one_m_log16 = iv_sub((S, S), log_16)
    b0_m1_per_z = iv_sub(iv_frac(29028, 1000), iv_div(one_m_log16, iv_frac(r1_cfg.z_end_num, r1_cfg.z_end_den)))
    tail_m = iv_div(
        iv_add(iv_int(4), iv_mul(iv_int(108 * 10**7), iv_sub(iv_log_int(10**9), (S, S)))),
        scale["e_41828"],
    )
    need(tail_m[1] * (10**9) < 15 * S, ("r1_k2_m_tail_15e9", tail_m))
    m_term_exact = iv_add(iv_div(iv_mul(iv_frac(2754, 1000), b0_m1_per_z), u_1), tail_m)
    k2_m_claimed = (
        iv_frac(r1_cfg.k2_m_bound_ppm, 10**6)
        if k2_m_bound_override is None
        else k2_m_bound_override
    )
    iv_check(k2_m_claimed, "r1_k2_m_claimed")
    need(k2_m_claimed[0] >= m_term_exact[1], ("r1_k2_m_bound", k2_m_claimed, m_term_exact))

    # Y-term (2A(Y)/Y <= 1.42 => 2.7*1.42 = 3.834) <= 0.000092 < 0.000113:
    y_term_exact = iv_div(iv_mul(iv_frac(3834, 1000), iv_add(a0_1, (S, S))), v_1)
    k2_y_claimed = iv_frac(r1_cfg.k2_y_bound_ppm, 10**6)
    need(k2_y_claimed[0] >= y_term_exact[1], ("r1_k2_y_bound", k2_y_claimed, y_term_exact))

    # max(M, Y)-term using exact exp(20.914) when factoring out z*exp(-12.80*(z - 1)): <= 0.000001:
    max_term_exact = iv_div(iv_mul(iv_frac(2201, 100), iv_frac(43828, 1000)), scale["e_20914"])
    k2_max_claimed = iv_frac(r1_cfg.k2_max_bound_ppm, 10**6)
    need(k2_max_claimed[0] >= max_term_exact[1], ("r1_k2_max_bound", k2_max_claimed, max_term_exact))

    # Consistent upper envelopes B_env = 0.001600, A_env = 0.009287, J_env = 0.000210:
    beta_half = iv_div(ms_info["beta_r1"], iv_int(2))
    need(beta_half[1] * 100 < 475 * S, ("r1_beta_half", beta_half))
    k2_lit_hi = iv_mul(iv_frac(475, 100), iv_add(iv_add(k2_m_claimed, k2_y_claimed), k2_max_claimed))
    b_env_iv = iv_frac(r1_cfg.b_env_ppm, 10**6)
    need(k2_lit_hi[1] < b_env_iv[0], ("r1_B_env_0001600", k2_lit_hi, b_env_iv))

    int_logy = iv_add(
        iv_div(iv_sub(iv_mul(b0_1, b0_1), iv_mul(a0_1, a0_1)), iv_int(2)),
        iv_mul(iv_frac(3, 2), b0_1),
    )
    need(int_logy[1] < 391 * S, ("r1_int_logy_391", int_logy))
    k1_1_iv = iv_mul(iv_frac(475, 100), iv_int(391))
    iv_verify_rational(k1_1_iv, 185725, 100, "r1_K1_1857_25")
    k1_over_r = iv_div(k1_1_iv, iv_int(r_maj))
    k1_over_b1 = iv_div(k1_1_iv, b1_iv)
    a_env_iv = iv_frac(r1_cfg.a_env_ppm, 10**6)
    j_env_iv = iv_frac(r1_cfg.j_env_ppm, 10**6)
    need(k1_over_r[1] < a_env_iv[0], ("r1_A_env_0009287", k1_over_r, a_env_iv))
    need(k1_over_b1[1] < j_env_iv[0], ("r1_J_env_0000210", k1_over_b1, j_env_iv))

    c_mu_0 = iv_add(iv_frac(36, 100), iv_mul(iv_frac(44, 100), iv_sqrt(iv_div(iv_int(10000), u_1))))
    need(c_mu_0[1] * 100 < 44 * S, ("r1_mu_coeff_044", c_mu_0))
    c_mu = iv_mul(iv_div(c_mu_0, iv_frac(28, 10)), iv_sqrt(iv_mul(iv_frac(102, 100), iv_frac(423, 10))))
    need(c_mu[1] * 100 < 104 * S, ("r1_mu_pref_104", c_mu))
    mu_u_part = iv_div(iv_mul(c_mu, iv_frac(33, 10)), iv_sqrt(u_1))
    mu_b1_part = iv_div(c_mu, iv_sqrt(b1_iv))
    mu_r_part = iv_div(c_mu, iv_sqrt(iv_int(r_maj)))
    need(mu_u_part[1] * 10**5 < 571 * S, ("r1_mu_u_00571", mu_u_part))
    need(mu_b1_part[1] * 10**5 < 35 * S, ("r1_mu_b1_00035", mu_b1_part))
    need(mu_r_part[1] * 10**5 < 233 * S, ("r1_mu_r_00233", mu_r_part))

    # Propagate returned Regime I Type I bounds with explicit 1/lambda_1 <= 1/(1 - 10^-6) and prime-power (< 10^-6) debit:
    mu_u_iv = iv_frac(r1_cfg.mu_u_1e5, 10**5)
    mu_r_iv = iv_frac(r1_cfg.mu_r_1e4, 10**4)
    floor_const_iv = iv_frac(r1_cfg.floor_const_1e5, 10**5)
    need(up(mu_u_part[1] * (10**6), 10**6 - 1) <= mu_u_iv[0], ("r1_mu_u_div_compat", mu_u_part, mu_u_iv))
    need(up(mu_r_part[1] * (10**6), 10**6 - 1) <= mu_r_iv[0], ("r1_mu_r_div_compat", mu_r_part, mu_r_iv))
    far_plus_b1 = iv_add(r1_t1_info["far_t1"], mu_b1_part)
    floor_actual_hi = up(far_plus_b1[1] * (10**6), 10**6 - 1) + (S // 10**6) + (S // 10**7)
    need(floor_actual_hi <= floor_const_iv[0], ("r1_floor_const_actual", floor_actual_hi, floor_const_iv))
    need(r1_cfg.i_far_1e5 + 35 <= r1_cfg.floor_const_1e5, ("r1_floor_const_compat", r1_cfg))

    return {
        "b_env_iv": b_env_iv,
        "a_env_iv": a_env_iv,
        "j_env_iv": j_env_iv,
        "mu_u_iv": mu_u_iv,
        "mu_r_iv": mu_r_iv,
        "floor_const_iv": floor_const_iv,
    }


def verify_regime1_sweep(r1_cfg, r1_bounds, r1_t1_info, zero_info, rest_info, c_half_info):
    """64-cell outward-interval sweep across Regime I [1.0, 1.32] using propagated Type I bounds and consistent envelopes."""
    for a_num, b_num, t_num, t_den in [
        (9287, 1600, 1, 2),
        (9287, 1600, 1, 10),
        (9287, 1600, 1, 45),
        (16180, 36, 1, 4),
    ]:
        a_iv = iv_frac(a_num, 10**6)
        b_iv = iv_frac(b_num, 10**6)
        t_iv = iv_frac(t_num, t_den)
        lhs = iv_sub(iv_sqrt(iv_add(iv_mul(a_iv, t_iv), b_iv)), iv_sqrt(b_iv))
        rhs = iv_mul(iv_sqrt(t_iv), iv_sub(iv_sqrt(iv_add(a_iv, b_iv)), iv_sqrt(b_iv)))
        need(lhs[1] < rhs[0], ("floor_excess_point", a_num, b_num, t_num, t_den))

    b_env = r1_bounds["b_env_iv"]
    a_env = r1_bounds["a_env_iv"]
    j_env = r1_bounds["j_env_iv"]
    # Delta_env(z) <= sqrt(A_env(z_end)) < 0.128, so Delta_env / (1 - 1e-6) adds <= 0.128e-6 / (1 - 1e-6):
    z_end_iv = iv_frac(r1_cfg.z_end_num, r1_cfg.z_end_den)
    delta_cap_hi = iv_sqrt(iv_mul(a_env, iv_mul(z_end_iv, z_end_iv)))[1]
    need(delta_cap_hi * 1000 < 128 * S, ("r1_delta_env_cap_0128", delta_cap_hi))
    # Propagate returned Regime I near Type I coefficient (including 1/lambda_1 and full Delta_env division loss):
    near_r_div_hi = up(r1_t1_info["near_r_hi"] * (10**6) + delta_cap_hi, 10**6 - 1)
    i_near_cfg_iv = iv_frac(r1_cfg.i_near_1e4, 10**4)
    need(near_r_div_hi <= i_near_cfg_iv[0], ("r1_sweep_near_type1_cap", near_r_div_hi, i_near_cfg_iv))
    floor_const = r1_bounds["floor_const_iv"]
    mid_static = (zero_info["mid_static_hi"], zero_info["mid_static_hi"])
    mid_low = (zero_info["mid_low_coeff"][1], zero_info["mid_low_coeff"][1])
    rest_hi = max(rest_info["rest_cost"][1], (15 * S) // 1000)

    steps = r1_cfg.steps
    span_num = r1_cfg.z_end_num - r1_cfg.z_end_den
    span_den = r1_cfg.z_end_den * steps
    worst_hi = 0
    for idx in range(steps):
        zlo = iv_frac(span_den + idx * span_num, span_den)
        zhi = iv_frac(span_den + (idx + 1) * span_num, span_den)

        # B_env(z) = 0.001600 * z * exp(-12.80*(z - 1)) strictly decreases on z >= 1.
        e128_lo = iv_exp_neg(1280 * idx * span_num, 100 * span_den)
        e128_hi = iv_exp_neg(1280 * (idx + 1) * span_num, 100 * span_den)
        b_max = iv_mul(iv_mul(b_env, zlo), e128_lo)
        b_min = iv_mul(iv_mul(b_env, zhi), e128_hi)

        zlo2 = iv_mul(zlo, zlo)
        zhi2 = iv_mul(zhi, zhi)
        j_min = iv_mul(j_env, zlo2)
        j_max = iv_mul(j_env, zhi2)
        a_max = iv_mul(a_env, zhi2)

        e209_lo = iv_exp_neg(20914 * idx * span_num, 1000 * span_den)
        mid_pv_max = iv_add(mid_static, iv_mul(mid_low, e209_lo))
        mid_pv_env = iv_add(iv_frac(70, 10000), iv_mul(iv_frac(160, 10000), e209_lo))
        e64_lo = iv_exp_neg(640 * idx * span_num, 100 * span_den)
        e64_hi = iv_exp_neg(640 * (idx + 1) * span_num, 100 * span_den)
        mu_part_min = iv_mul(iv_mul(r1_bounds["mu_u_iv"], iv_sqrt(zhi)), e64_hi)
        fglob_min_core = iv_add(iv_sqrt(iv_add(b_min, j_min)), floor_const)
        fglob_min_full = iv_add(fglob_min_core, mu_part_min)
        need(mid_pv_max[1] < fglob_min_core[0], ("mid_absorption", idx, mid_pv_max, fglob_min_core))
        need(
            fglob_min_full[0] - mid_pv_env[1] > (148 * S) // 10000,
            ("mid_absorption_slack_00148", idx, fglob_min_full, mid_pv_env),
        )

        mu_part = iv_mul(iv_mul(r1_bounds["mu_u_iv"], iv_sqrt(zlo)), e64_lo)
        fglob_max = iv_add(iv_add(iv_sqrt(iv_add(b_max, j_max)), mu_part), floor_const)

        z_coeff = iv_frac(r1_cfg.z_energy_coeff_c, 100)
        term1 = iv_mul(iv_mul(z_coeff, zhi), fglob_max)

        delta_max = iv_sub(iv_sqrt(iv_add(a_max, b_min)), iv_sqrt(b_min))
        near_coeff = iv_add(
            iv_add(delta_max, iv_mul(r1_bounds["mu_r_iv"], iv_sqrt(zhi))),
            i_near_cfg_iv,
        )

        offset = iv_frac(idx * span_num, span_den)
        den_c = iv_add(c_half_info["base"], iv_mul(c_half_info["slope"], offset))
        c_max = iv_div(c_half_info["numerator"], den_c)
        term2 = iv_mul(iv_mul(iv_mul(z_coeff, zlo), c_max), near_coeff)

        total_hi = term1[1] + term2[1] + rest_hi
        need(total_hi * 1000 < r1_cfg.m_cap_milli * S, ("regime1_sweep", idx, total_hi))
        if total_hi > worst_hi:
            worst_hi = total_hi

    need(worst_hi * 100000 < 200239 * S, ("regime1_worst_200239", worst_hi))
    return {"regime1_worst_hi": worst_hi}


def verify_regime2_log_v_bounds(
    l2_start_num=55212,
    l2_start_den=1000,
    near_slope_milli=15212,
    near_const_iv=None,
    far_slope_milli=15712,
    far_const_iv=None,
):
    """Verify exact Regime II log V lower bounds (15.212h + log 1.6 near, 15.712h + log 1.6 far) and decay rates."""
    log_16 = iv_log_frac(16, 10)
    l2_start = iv_frac(l2_start_num, l2_start_den)
    true_near_slope = iv_sub(l2_start, iv_int(40))
    true_far_slope = iv_sub(l2_start, iv_frac(395, 10))

    ns = iv_frac(near_slope_milli, 1000)
    fs = iv_frac(far_slope_milli, 1000)

    if near_const_iv is None:
        # Symbolic log(1.6) cancels identically; check exact directed slope inequality:
        need(ns[1] <= true_near_slope[0], ("r2_logV_near_slope_too_large", ns, true_near_slope))
    else:
        iv_check(near_const_iv, "r2_near_const")
        need(iv_add(ns, near_const_iv)[1] <= iv_add(true_near_slope, log_16)[0], ("r2_logV_near_invalid_at_h1", ns, near_const_iv))
        need(
            iv_add(iv_scale(ns, 2), near_const_iv)[1] <= iv_add(iv_scale(true_near_slope, 2), log_16)[0],
            ("r2_logV_near_invalid_at_h2", ns, near_const_iv),
        )
        need(ns[1] <= true_near_slope[0], ("r2_logV_near_slope_too_large", ns, true_near_slope))

    if far_const_iv is None:
        need(fs[1] <= true_far_slope[0], ("r2_logV_far_slope_too_large", fs, true_far_slope))
    else:
        iv_check(far_const_iv, "r2_far_const")
        need(iv_add(fs, far_const_iv)[1] <= iv_add(true_far_slope, log_16)[0], ("r2_logV_far_invalid_at_h1", fs, far_const_iv))
        need(
            iv_add(iv_scale(fs, 2), far_const_iv)[1] <= iv_add(iv_scale(true_far_slope, 2), log_16)[0],
            ("r2_logV_far_invalid_at_h2", fs, far_const_iv),
        )
        need(fs[1] <= true_far_slope[0], ("r2_logV_far_slope_too_large", fs, true_far_slope))

    need(iv_sub(iv_div(ns, iv_int(2)), iv_frac(1, 2))[0] * 10 > 68 * S, ("r2_near_decay_gt_68", ns))
    need(iv_sub(iv_div(fs, iv_int(2)), iv_frac(1, 2))[0] > 6 * S, ("r2_far_decay_gt_60", fs))

    v_near_h1 = iv_mul(iv_frac(16, 10), iv_exp_pos(near_slope_milli, 1000))
    v_far_h1 = iv_mul(iv_frac(16, 10), iv_exp_pos(far_slope_milli, 1000))
    need(v_far_h1[0] > 10650000 * S, ("r2_v_far_h1_1065e4", v_far_h1))
    return {"log_16": log_16, "v_near_h1": v_near_h1, "v_far_h1": v_far_h1}


def verify_regime2_near_type1(
    r_maj=R_MAJ,
    pi_iv=None,
    use_signed_cancellation=True,
    l_test=5000,
):
    """Uniform Regime II Near Type I bound (all L >= 55.212 to infinity) + resonant q = 200003 check.

    Combines exact signed resonant cancellation in I_a + I_b + I_c (|I^(0)| <= 0.001129) with the
    factored (k, d) unimodal progression bound on I_c^(nr) (<= 7.80e-7) and exponentially decaying
    non-resonant/tail bounds, yielding |I_a + I_b + I_c| <= 0.001130 * (R/rho)^(2/5) << 0.012 * (R/rho)^(2/5).
    """
    if pi_iv is None:
        pi_iv = iv_pi()
    l2_iv = iv_log_int(2)
    l4_iv = iv_log_int(4)
    l16_iv = iv_log_frac(16, 10)
    pi2_iv = iv_mul(pi_iv, pi_iv)

    c_v = iv_frac(122, 100)
    c_v1 = iv_frac(330, 100)
    m_v1 = iv_frac(14, 10)
    lam_cap = iv_frac(122, 100)

    # Elementary Fourier, Chebyshev-Legendre, and non-resonant separation constants:
    need(iv_div(iv_int(48), iv_scale(pi2_iv, 4))[1] < c_v[0], "r2_t1_Cv")
    need(iv_add(iv_scale(l2_iv, 160), iv_int(16))[1] < 130 * S, "r2_t1_v1_pp1")
    need(iv_div(iv_int(130), iv_scale(pi2_iv, 4))[1] < c_v1[0], "r2_t1_Cv1")
    need(iv_sub(pi2_iv, iv_int(4))[1] < 6 * S, "r2_t1_tail_6")
    need(l4_iv[1] < m_v1[0], "r2_t1_Mv1")
    need(29 * 100 < 24 * 122, "r2_t1_lam_29_24")

    v_min = iv_mul(iv_frac(16, 10), iv_exp_pos(15212, 1000))
    need(v_min[0] > 6460000 * S, ("r2_t1_Vmin", v_min))
    log_vmin = iv_log_iv(v_min)
    lem2_hi = iv_sub(iv_add(iv_add((S, S), iv_div(log_vmin, v_min)), l2_iv), l16_iv)
    need(lem2_hi[1] * 100 < 123 * S, ("r2_t1_lem2_hi_123", lem2_hi))
    lem2_lo = iv_add(
        iv_sub(
            iv_frac(187, 10),
            iv_add(l16_iv, iv_div(iv_add((S, S), iv_div(log_vmin, iv_int(2))), v_min)),
        ),
        iv_mul(l2_iv, iv_frac((1 << 19) - 1, 1 << 19)),
    )
    need(lem2_lo[0] * 100 > 1892 * S, ("r2_t1_lem2_lo_1892", lem2_lo))

    ratio_t = iv_div(iv_int(8), iv_exp_pos(17412, 1000))
    need(ratio_t[1] * 10**8 < 22 * S, ("r2_t1_ratio_t", ratio_t))
    step3_fac = iv_div(iv_int(4), iv_pow_int(iv_sub((S, S), ratio_t), 2))
    need(step3_fac[1] * 10**5 < 400001 * S, ("r2_t1_step3_fac", step3_fac))

    # Step 1: Signed resonant cancellation |I^(0)| * (rho/R)^(2/5) <= 0.001129.
    pref = iv_fifth_sq(1, r_maj)
    need(pref[1] * 10**5 < 758 * S, ("r2_t1_pref_R", pref))

    def poly_P_h1(u_iv):
        pos = iv_add(iv_frac(485982, 1000), iv_div(iv_mul(u_iv, u_iv), iv_int(2)))
        neg = iv_mul(iv_frac(15615, 1000), u_iv)
        return iv_sub(pos, neg)

    p_at_r = poly_P_h1(iv_log_int(r_maj))
    p_at_17 = poly_P_h1(iv_int(17))
    need(p_at_r[1] < 370 * S and p_at_17[1] < 370 * S, ("r2_t1_poly_h1_370", p_at_r, p_at_17))
    i0_1a_h1 = iv_div(iv_mul(iv_frac(61, 100), (min(p_at_r[0], p_at_17[0]), max(p_at_r[1], p_at_17[1]))), iv_int(r_maj))

    need(400 * 2 - 15 * 17 * 2 + 17 * 17 == 579, "r2_t1_p17_h2_coeff")
    need(82300 - 615 * 17 == 71845, "r2_t1_p17_h1_coeff")
    need(289500 + 71845 + 3682 < 366000, "r2_t1_p17_sum_366")
    i0_1a_hgt1 = iv_div(iv_mul(iv_mul(iv_frac(61, 100), iv_int(366)), pref), iv_exp_pos(102, 10))
    need(i0_1a_hgt1[1] * 10**6 < 63 * S, ("r2_t1_i0_1a_hgt1", i0_1a_hgt1))

    need(330 * 100 < 122 * 271, "r2_t1_cv1_over_cv")
    need((6550 + 394) * (100 + 14) < 793 * 1000, "r2_t1_sub1b_793")
    sub1b_fac = iv_mul(iv_mul(iv_frac(61, 100), iv_div(c_v, iv_int(16))), iv_int(793))
    i0_1b_h1 = iv_div(sub1b_fac, iv_int(r_maj))
    i0_1b_hgt1 = iv_div(iv_mul(sub1b_fac, pref), iv_exp_pos(102, 10))
    need(i0_1b_h1[1] * 10**6 < 185 * S and i0_1b_hgt1[1] * 10**6 < 11 * S, ("r2_t1_i0_1b", i0_1b_h1, i0_1b_hgt1))

    i0_max_hi = max(i0_1a_h1[1], i0_1a_hgt1[1], i0_1b_h1[1], i0_1b_hgt1[1])
    need(i0_max_hi * 10**6 < 1129 * S, ("r2_t1_i0_0001129", i0_max_hi))

    # Step 2: Factored (k, d) unimodal progression bound |I_c^(nr)| * (rho/R)^(2/5) <= 7.80e-7.
    sqrt_cv = iv_sqrt(c_v)
    e08 = iv_exp_pos(8, 10)
    y1_fac = iv_mul(iv_frac(16, 10), e08)
    b_int = iv_div(iv_mul(iv_mul(iv_mul(lam_cap, iv_scale(sqrt_cv, 6)), y1_fac), pref), iv_exp_pos(132, 10))
    b_sup = iv_div(
        iv_mul(iv_mul(iv_mul(lam_cap, iv_frac(24, 10)), iv_add(iv_int(8), iv_scale(sqrt_cv, 2))), iv_scale(pref, 18)),
        iv_exp_pos(162, 10),
    )
    need(17 * 10 < 162 * 18, "r2_t1_sup_monotone")
    ic_nr_hi = b_int[1] + b_sup[1]
    need(ic_nr_hi * 10**9 < 780 * S, ("r2_t1_ic_nr_780e7", ic_nr_hi))

    # Step 3: Exponentially decaying non-resonant I_a, I_b and all tails (< 1.62e-12).
    ab_num = iv_mul(
        iv_mul(
            iv_mul(pref, iv_mul(lam_cap, iv_mul(iv_frac(14005, 1000), iv_frac(26, 100)))),
            iv_exp_pos(16, 10),
        ),
        iv_add(iv_mul(iv_frac(55212, 1000), c_v), c_v1),
    )
    e29624 = iv_exp_pos(29624, 1000)
    need(ab_num[1] * 10**14 < 161 * e29624[0], ("r2_t1_ab_161e12", ab_num, e29624))
    ab_hi = up(ab_num[1] * S, e29624[0])

    ictl_num = iv_mul(iv_mul(pref, iv_mul(iv_scale(lam_cap, 18), c_v)), iv_mul(y1_fac, y1_fac))
    e332 = iv_exp_pos(332, 10)
    need(ictl_num[1] * 10**17 < 983 * e332[0], ("r2_t1_ictl_983e15", ictl_num, e332))
    ictl_hi = up(ictl_num[1] * S, e332[0])

    # Step 4: Combined uniform Near Type I bound <= 0.001130 * (R/rho)^(2/5) << 0.012 * (R/rho)^(2/5).
    total_hi = i0_max_hi + ic_nr_hi + ab_hi + ictl_hi
    need(total_hi * 10**6 < 1130 * S and total_hi * 1000 < 12 * S, ("r2_t1_total_0001130", total_hi))

    # Explicit resonant test case q = 200003 (2*alpha = 1/200003, Delta = 0, rho = 200003, h = 1):
    q_res = 200003
    need(is_prime_trial(q_res) and q_res > r_maj, ("r2_t1_q200003_prime", q_res))
    u_res = iv_log_int(q_res)
    scale_res = iv_fifth_sq(q_res, r_maj)
    if use_signed_cancellation:
        i0_res = iv_div(iv_mul(iv_frac(61, 100), poly_P_h1(u_res)), iv_int(q_res))
    else:
        # Uncancelled separate |I_a| term at L = l_test diverges as A(q)*(L - log q)/(2q):
        e16_res = iv_exp_pos(16, 1)
        e208_res = iv_exp_pos(208, 10)
        need(44 * q_res * S < e16_res[0] and e16_res[1] < 45 * q_res * S, "r2_t1_q200003_u_floor")
        need(5398 * q_res * S < e208_res[0] and e208_res[1] < 5399 * q_res * S, "r2_t1_q200003_w_floor")
        h_diff_lo = sum(S // j for j in range(45, 5399))
        h_diff_hi = sum(up(S, j) for j in range(45, 5399))
        a_res = iv_div((h_diff_lo, h_diff_hi), iv_frac(48, 10))
        i0_res = iv_div(iv_mul(a_res, iv_sub(iv_int(l_test), u_res)), iv_int(2 * q_res))

    res_int = iv_div(iv_mul(iv_mul(lam_cap, iv_scale(sqrt_cv, 6)), y1_fac), iv_exp_pos(20, 1))
    res_sup = iv_div(
        iv_mul(
            iv_mul(iv_mul(lam_cap, iv_frac(24, 10)), iv_add(iv_int(8), iv_scale(sqrt_cv, 2))),
            iv_scale(iv_add((S, S), u_res), q_res),
        ),
        iv_exp_pos(40, 1),
    )
    res_tail = iv_div(iv_mul(iv_mul(iv_scale(lam_cap, 18), c_v), iv_mul(y1_fac, y1_fac)), iv_exp_pos(40, 1))
    res_tot = iv_add(iv_add(i0_res, iv_add(res_int, res_sup)), iv_add(res_tail, iv_frac(1, 10**12)))
    res_scaled = iv_mul(res_tot, scale_res)
    need(
        res_scaled[1] * 10**6 < 1129 * S and res_scaled[1] * 1000 < 12 * S,
        ("r2_near_type1_q200003_cap", res_scaled),
    )

    return {
        "i0_max_hi": i0_max_hi,
        "ic_nr_hi": ic_nr_hi,
        "total_hi": total_hi,
        "q200003_scaled": res_scaled,
    }


def verify_regime2_far_type1(pi_iv=None, r_exp_milli=17000, cap_1e5=9):
    """Derive and verify Regime II Far Type I (21c): |I_far| < 0.00009 * exp(-6*(z' - 1)) for all z' >= 1."""
    if pi_iv is None:
        pi_iv = iv_pi()
    l16_iv = iv_log_frac(16, 10)
    c_v = iv_frac(122, 100)
    c_v1 = iv_frac(330, 100)
    m_v1 = iv_frac(14, 10)
    # Pointwise |lambda_d| <= 1 + 0.61/4.05 < 1.16 in Regime II Far (D_1 >= 4.05):
    lam_f = iv_add((S, S), iv_div(iv_frac(61, 100), iv_frac(405, 100)))
    need(lam_f[1] * 100 < 116 * S, ("r2_far_t1_lam_116", lam_f))
    lam_c = iv_frac(116, 100)

    l_start = iv_frac(55212, 1000)
    r_exp = iv_frac(r_exp_milli, 1000)
    e_r = iv_exp_pos(r_exp_milli, 1000)
    e_08 = iv_exp_pos(8, 10)
    e_1975 = iv_exp_pos(1975, 100)
    e_35462 = iv_exp_pos(35462, 1000)

    log_y1_h1 = iv_add(iv_add(iv_frac(35462, 1000), iv_frac(8, 10)), l16_iv)
    need(log_y1_h1[1] * 100 < 3674 * S, ("r2_far_t1_logY1", log_y1_h1))
    log_w_h1 = iv_frac(2055, 100)

    # Term 1 (k = 0, q | l, q > r = e^(r_exp*h)):
    f1_a = iv_mul(lam_c, l_start)
    f1_b = lam_c
    f1_c = iv_mul(lam_c, log_y1_h1)
    lw_over_r = iv_add((S, S), iv_sub(log_w_h1, r_exp))
    ly1_over_r = iv_add((S, S), iv_sub(log_y1_h1, r_exp))
    t1_num = iv_add(
        iv_add(iv_mul(f1_a, lw_over_r), iv_mul(iv_mul(f1_b, m_v1), lw_over_r)),
        iv_mul(f1_c, ly1_over_r),
    )
    t1 = iv_div(t1_num, iv_scale(e_r, 2))
    need(t1[1] * (10**6) < 26 * S, ("r2_far_t1_k0_26e6", t1))

    # Supremum at h=1. The factor 1+log Q_1 grows at most linearly for h >= 1.
    log_q1_coeff = iv_sub(iv_add((S, S), iv_sub(l_start, r_exp)), iv_log_frac(79, 10))
    rt_cv = iv_sqrt(c_v)
    rt_mv1_cv1 = iv_sqrt(iv_mul(m_v1, c_v1))
    sum_f_rt = iv_add(iv_add(iv_mul(f1_a, rt_cv), iv_mul(f1_b, rt_mv1_cv1)), iv_mul(f1_c, rt_cv))
    sum_f_mf = iv_add(iv_add(f1_a, iv_mul(f1_b, m_v1)), f1_c)
    t2_main = iv_div(iv_mul(iv_scale(log_q1_coeff, 2), sum_f_rt), iv_mul(iv_frac(79, 10), e_r))
    e_l_minus_r = iv_exp_pos(55212 - r_exp_milli, 1000)
    t2_tiny = iv_div(iv_mul(iv_mul(log_q1_coeff, iv_frac(79, 10)), sum_f_mf), e_l_minus_r)
    t2 = iv_add(t2_main, t2_tiny)
    need(t2[1] * (10**6) < 47 * S, ("r2_far_t1_sup_47e6", t2))

    # Term 3 (k != 0, integral sum): sum 4*F*sqrt(M_f*C_f)*Y/x:
    y1_over_x_f = iv_div(iv_mul(iv_frac(16, 10), e_08), e_1975)
    w_over_x_f = iv_div(e_08, e_35462)
    t3_c = iv_mul(iv_scale(iv_mul(f1_c, rt_cv), 4), y1_over_x_f)
    t3_ab = iv_mul(iv_scale(iv_add(iv_mul(f1_a, rt_cv), iv_mul(f1_b, rt_mv1_cv1)), 4), w_over_x_f)
    t3 = iv_add(t3_c, t3_ab)
    need(t3[1] * (10**7) < 18 * S, ("r2_far_t1_int_18e7", t3))

    # Term 4 (non-nearest Poisson tails, single-rounding square): sum 6*F*C_f*1.01*(Y/x)^2:
    t4_c_hi = iv_mul_pow_hi(iv_mul(iv_scale(f1_c, 6), iv_mul(c_v, iv_frac(101, 100))), y1_over_x_f, 2)
    t4_ab_hi = iv_mul_pow_hi(
        iv_mul(iv_scale(iv_add(iv_mul(f1_a, c_v), iv_mul(f1_b, c_v1)), 6), iv_frac(101, 100)),
        w_over_x_f,
        2,
    )
    t4 = (0, t4_c_hi + t4_ab_hi)
    need(t4[1] * (10**10) < 1 * S, ("r2_far_t1_tail_1e10", t4))

    # Decay rates after pulling out exp(-6*(h - 1)):
    need(iv_sub(r_exp, iv_int(6))[0] > 2 * S, ("r2_far_t1_decay_12", r_exp))
    need(iv_sub(iv_frac(1975, 100), iv_int(6))[0] > S, "r2_far_t1_decay_3")
    need(iv_sub(iv_frac(395, 10), iv_int(6))[0] > S, "r2_far_t1_decay_4")

    total = iv_add(iv_add(t1, t2), iv_add(t3, t4))
    need(total[1] * (10**5) < cap_1e5 * S, ("r2_far_t1_00009", total))
    return {"t1": t1, "t2": t2, "t3": t3, "t4": t4, "total": total}


def verify_regime2_decay_rates(r2_cfg):
    """Nonvacuous parameter-driven verification of strict h >= 1 decay in Regime II Near and Far."""
    l2_start = iv_frac(r2_cfg.l_start_num, r2_cfg.l_start_den)
    near_v_slope = iv_frac(r2_cfg.near_log_v_slope_milli, 1000)
    far_v_slope = iv_frac(r2_cfg.far_log_v_slope_milli, 1000)

    # Near Bilinear (h >= 1): multiplying by (rho/R)^(2/5) ~ exp(6.8*h) gives squared rate 13.6*h.
    # For g(h) = h^p * exp(-lam*h), g'(h)/g(h) = p/h - lam <= p - lam < 0 on [1, infty) iff p < lam.
    near_scale_rate = iv_frac(2 * 17, 5)
    near_sq_rate = iv_scale(near_scale_rate, 2)
    lam_n1 = iv_sub(iv_int(17), near_sq_rate)
    lam_n2 = iv_sub(iv_int(16), near_sq_rate)
    lam_n3 = iv_sub(near_v_slope, near_sq_rate)
    lam_ns = iv_sub(iv_int(8), near_scale_rate)
    lam_nrem = iv_sub(iv_div(iv_add(iv_int(17), near_v_slope), iv_int(2)), near_scale_rate)
    need(
        lam_n1[0] > 2 * S
        and lam_n2[0] > S
        and lam_n3[0] > S
        and lam_ns[0] * 2 > S
        and lam_nrem[0] > 0,
        ("r2_near_h_gt_1_decay", lam_n1, lam_n2, lam_n3, lam_ns, lam_nrem),
    )
    step_n3 = iv_mul(iv_frac(101, 100), iv_exp_neg_iv(iv_div(lam_n3, iv_int(100))))
    need(step_n3[1] < S, ("r2_near_step_decay", step_n3))

    # Far region (h = z' >= 1): extracting exp(-6*(h - 1)) gives squared rate 12*h.
    far_decay = iv_int(6)
    far_sq_decay = iv_scale(far_decay, 2)
    lam_f1 = iv_sub(iv_int(17), far_sq_decay)
    lam_f2 = iv_sub(iv_frac(165, 10), far_sq_decay)
    lam_f3 = iv_sub(far_v_slope, far_sq_decay)
    lam_f4 = iv_sub(iv_div(l2_start, iv_int(2)), far_sq_decay)
    lam_fs = iv_sub(iv_frac(825, 100), far_decay)
    need(
        lam_f1[0] > 2 * S
        and lam_f2[0] > S
        and lam_f3[0] > S
        and lam_f4[0] > S
        and lam_fs[0] * 2 > S
        and far_decay[0] > S,
        ("r2_far_h_decay_ge_6", lam_f1, lam_f2, lam_f3, lam_f4, lam_fs),
    )
    step_f3 = iv_mul(iv_frac(101, 100), iv_exp_neg_iv(iv_div(lam_f3, iv_int(100))))
    need(step_f3[1] < S, ("r2_far_step_decay", step_f3))
    return {"lam_n3": lam_n3, "lam_f3": lam_f3}


def verify_regime2_uniformity(
    r1_cfg,
    r2_cfg,
    zero_info,
    lambda_info,
    ms_info,
    near_t1_info,
    far_t1_info,
    c25_info,
    rest_info,
    r_maj=R_MAJ,
):
    """Unconditional uniform Regime II verification for ALL L >= 55.212 (z' in [1, infty))."""
    verify_regime_overlap(r1_cfg, r2_cfg)
    log_v_info = verify_regime2_log_v_bounds(
        l2_start_num=r2_cfg.l_start_num,
        l2_start_den=r2_cfg.l_start_den,
        near_slope_milli=r2_cfg.near_log_v_slope_milli,
        far_slope_milli=r2_cfg.far_log_v_slope_milli,
    )
    verify_regime2_decay_rates(r2_cfg)

    l1_start = iv_frac(r1_cfg.l0_num, r1_cfg.l0_den)
    l2_start = iv_frac(r2_cfg.l_start_num, r2_cfg.l_start_den)
    need(iv_mul(iv_frac(502, 1000), l2_start)[1] * 100 < r2_cfg.z_energy_coeff_c * S, "r2_z_energy_2775")

    # 1. Uniform gain-quotient envelope C(rho):
    l_r = iv_log_int(r_maj)
    l_64 = iv_log_int(64)
    l_969 = iv_log_int(9699690)
    need(iv_add(iv_add(l_64, l_r), iv_frac(894, 100))[1] * 10 < 254 * S, "r2_C_at_R")
    u1_lo = iv_sub(l_969, l_r)[0]
    u1_num = (46 * u1_lo) // (1000 * 10**6)
    need(
        iv_mul(iv_frac(254, 10), iv_exp_pos(u1_num, 10**6))[0] > iv_add(iv_add(l_64, l_969), iv_frac(956, 100))[1],
        "r2_C_at_9699690",
    )
    u2_hi = iv_sub(iv_int(17), l_r)[1]
    u2_num = up(46 * u2_hi, 1000 * 10**6)
    need(iv_mul(iv_frac(254, 10), iv_exp_pos(u2_num, 10**6))[1] * 10 < 317 * S, "r2_C_at_e17")
    c_h_gt_1 = iv_add(
        iv_add(iv_frac(221, 10), l_64),
        iv_scale(iv_sub(iv_frac(453, 100), iv_mul(iv_frac(15, 100), l_r)), 2),
    )
    need(c_h_gt_1[1] * 10 < 317 * S, ("r2_C_h_gt_1", c_h_gt_1))

    # 2. Uniform Near Bilinear (<= 0.109 (R/rho)^(2/5)) via extra spacing on M < U and exact divisor bound:
    e16 = iv_exp_pos(16, 1)
    e17 = iv_exp_pos(17, 1)
    e8 = iv_exp_pos(8, 1)
    e165 = iv_exp_pos(165, 10)
    v_near_h1 = log_v_info["v_near_h1"]
    v_far_h1 = log_v_info["v_far_h1"]
    log_16 = log_v_info["log_16"]

    hb_near_actual = iv_div(ms_info["beta_r2_near"], iv_int(2))
    hb_far_actual = iv_div(ms_info["beta_r2_far"], iv_int(2))
    need(hb_near_actual[1] * 1000 < 3115 * S and hb_near_actual[1] * 100 < 316 * S, ("r2_hb_near", hb_near_actual))
    need(hb_far_actual[1] * 1000 < 3635 * S and hb_far_actual[1] * 100 < 375 * S, ("r2_hb_far", hb_far_actual))
    hb_near_cons = iv_frac(316, 100)
    hb_far_cons = iv_frac(375, 100)

    # At rho = R (C = 25.4):
    in_r = iv_add(
        iv_add(iv_div(iv_frac(104 * 255, 1000), iv_int(r_maj)), iv_div(iv_frac(43, 10), e16)),
        iv_div(iv_frac(3834, 1000), v_near_h1),
    )
    m_r = iv_sqrt(iv_mul(iv_mul(hb_near_cons, iv_frac(254, 10)), in_r))
    s_r = iv_mul(
        iv_div(iv_mul(iv_frac(375, 1000), iv_sqrt(iv_mul(iv_frac(102 * 104, 10000), iv_frac(254, 10)))), iv_frac(48, 10)),
        iv_add(iv_div((S, S), iv_sqrt(iv_int(r_maj))), iv_div(iv_int(4), e8)),
    )
    rem_r = iv_div(iv_mul(iv_frac(75, 100), iv_sqrt(hb_near_cons)), iv_sqrt(iv_mul(iv_int(r_maj), v_near_h1)))
    bil_r = iv_add(iv_add(m_r, s_r), rem_r)
    need(bil_r[1] * 1000 < r2_cfg.near_bilinear_milli * S, ("r2_near_bilin_at_R", bil_r))

    # At rho = e^17 (conservatively C = 34.0, exact multiplier (e^17/R)^(2/5)):
    mult17_hi = iv_fifth_sq(e17[1], r_maj * S)[1]
    in_17 = iv_add(
        iv_add(iv_div(iv_frac(104 * 255, 1000), e17), iv_div(iv_frac(43, 10), e16)),
        iv_div(iv_frac(3834, 1000), v_near_h1),
    )
    m_17 = iv_sqrt(iv_mul(iv_mul(hb_near_cons, iv_int(34)), in_17))
    s_17 = iv_mul(
        iv_div(iv_mul(iv_frac(375, 1000), iv_sqrt(iv_mul(iv_frac(102 * 104, 10000), iv_int(34)))), iv_frac(48, 10)),
        iv_add(iv_div((S, S), iv_sqrt(e17)), iv_div(iv_int(4), e8)),
    )
    rem_17 = iv_div(iv_mul(iv_frac(75, 100), iv_sqrt(hb_near_cons)), iv_sqrt(iv_mul(e17, v_near_h1)))
    bil_17_sc = iv_mul((0, mult17_hi), iv_add(iv_add(m_17, s_17), rem_17))
    need(bil_17_sc[1] * 1000 < r2_cfg.near_bilinear_milli * S, ("r2_near_bilin_at_e17", bil_17_sc))

    # 3. Combined Near bound (Near Bilinear + Near Type I, divided by lambda_1 >= 1 - 10^-7, plus prime powers):
    need(near_t1_info["total_hi"] * 10**6 < r2_cfg.near_type1_ppm * S, ("r2_near_t1_compat", near_t1_info))
    near_raw_hi = max(bil_r[1], bil_17_sc[1]) + near_t1_info["total_hi"]
    near_final_hi = up(near_raw_hi * 10**7, 10**7 - 1) + (S // 10**9)
    need(
        near_final_hi * 1000 < r2_cfg.near_proved_milli * S and near_final_hi * 1000 < r2_cfg.near_cons_milli * S,
        ("r2_near_combined_0111", near_final_hi),
    )

    # 4. Uniform Far region bound (<= 0.01335 < 0.014, wired to verified small-M and derived Far Type I (21c)):
    b0_f = iv_add(iv_frac(38712, 1000), log_16)
    a0_f = iv_add(iv_frac(15712, 1000), log_16)
    int_logy_f = iv_add(iv_div(iv_sub(iv_mul(b0_f, b0_f), iv_mul(a0_f, a0_f)), iv_int(2)), iv_mul(iv_frac(3, 2), b0_f))
    need(int_logy_f[1] < 696 * S, ("r2_far_int_logy_696", int_logy_f))
    need(iv_sub(b0_f, (S, S))[1] * 1000 < 38712 * S, ("r2_far_b0_m1", b0_f))
    need(iv_add(a0_f, (S, S))[1] * 1000 < 17183 * S, ("r2_far_a0_p1", a0_f))

    far_in = iv_add(
        iv_add(
            iv_add(
                iv_div(iv_int(696), e17),
                iv_div(iv_mul(iv_frac(276, 100), iv_frac(38712, 1000)), e165),
            ),
            iv_div(iv_mul(iv_frac(378, 100), iv_frac(17183, 1000)), v_far_h1),
        ),
        iv_frac(15, 10**10),
    )
    far_main = iv_sqrt(iv_mul(hb_far_cons, far_in))
    sm_r2_coeff = lambda_info["sm_r2_int"]
    need(sm_r2_coeff[1] * 100 < 34 * S, ("r2_far_sm_coeff_034", sm_r2_coeff))
    far_sm = iv_mul(
        iv_div(iv_mul(sm_r2_coeff, iv_sqrt(iv_mul(iv_frac(102, 100), iv_frac(55683, 1000)))), iv_frac(405, 100)),
        iv_add(iv_div((S, S), iv_sqrt(e17)), iv_div(iv_frac(330, 100), iv_sqrt(e165))),
    )
    need(far_sm[1] * 10**6 < 675 * S and far_sm[1] * 10**5 < 68 * S, ("r2_far_sm_00068", far_sm))
    far_t1_iv = far_t1_info["total"]
    need(far_t1_iv[1] * 10**5 < 9 * S, ("r2_far_t1_compat", far_t1_iv))
    far_tot = iv_add(
        iv_div(iv_add(iv_add(far_main, far_sm), far_t1_iv), iv_frac(10**7 - 1, 10**7)),
        iv_frac(1, 10**9),
    )
    need(
        far_tot[1] * 10**5 < r2_cfg.far_proved_1e5 * S and far_tot[1] * 1000 < r2_cfg.far_cap_milli * S,
        ("r2_far_001335_0014", far_tot),
    )

    # 5. M_mid Z-energy (< 28) and mid-arc cost (< 0.199) at Regime II's actual start L = 55.212 (exponent 6.692):
    g400k = iv_add(iv_log_int(2 * r_maj), iv_frac(148, 100))
    den_m2 = iv_sub(
        iv_add(iv_div(l2_start, iv_int(2)), iv_frac(107, 100)),
        iv_add(iv_div(iv_scale(iv_log_int(2), 3), iv_int(2)), iv_log_int(2 * r_maj)),
    )
    z_m2 = iv_div(iv_mul(g400k, iv_frac(r2_cfg.z_energy_coeff_c, 100)), den_m2)
    need(z_m2[1] < 28 * S, ("r2_mmid_Z_28", z_m2))

    need(
        zero_info["mid_static_hi"] * 10000 < 70 * S and zero_info["mid_low_coeff"][1] * 10000 < 160 * S,
        ("r2_mmid_inputs", zero_info["mid_static_hi"], zero_info["mid_low_coeff"]),
    )
    delta_half_l = iv_div(iv_sub(l2_start, l1_start), iv_int(2))
    if r1_cfg.l0_num == 41828 and r1_cfg.l0_den == 1000 and r2_cfg.l_start_num == 55212 and r2_cfg.l_start_den == 1000:
        iv_verify_rational(delta_half_l, 6692, 1000, "r2_overlap_exp_6692")
    pv_m2 = iv_add(iv_frac(70, 10000), iv_mul(iv_frac(160, 10000), iv_exp_neg_iv(delta_half_l)))
    need(pv_m2[1] * 10000 < 71 * S, ("r2_mmid_pv_0071", pv_m2))
    mmid_cost_r2 = iv_mul(pv_m2, z_m2)
    need(mmid_cost_r2[1] * 1000 < r2_cfg.mmid_z_milli * S, ("r2_mmid_cost_0199", mmid_cost_r2))
    need(rest_info["rest_cost"][1] * 1000 < 15 * S, "r2_restore_015")

    # 6. Global uniform Regime II total M_II(z') for ALL z' in [1, infty) (using z' * e^(-6(z'-1)) <= 1):
    z_e2 = iv_frac(r2_cfg.z_energy_coeff_c, 100)
    c25 = iv_frac(r2_cfg.c25_cap_milli, 1000)
    need(
        c25[0] >= c25_info["cap_c25"][1] and c25[0] >= c25_info["max_ratio_hi"],
        ("r2_c25_consistent", c25, c25_info["max_ratio_hi"]),
    )
    far_cap = iv_frac(r2_cfg.far_cap_milli, 1000)
    fixed_214 = iv_frac(r2_cfg.mmid_z_milli + 15, 1000)
    need(mmid_cost_r2[1] + rest_info["rest_cost"][1] < fixed_214[0], "r2_fixed_214")

    m2_proved = iv_add(
        iv_mul(iv_add(iv_mul(iv_frac(r2_cfg.near_proved_milli, 1000), c25), far_cap), z_e2),
        fixed_214,
    )
    m2_cons = iv_add(
        iv_mul(iv_add(iv_mul(iv_frac(r2_cfg.near_cons_milli, 1000), c25), far_cap), z_e2),
        fixed_214,
    )
    need(m2_proved[1] * 10000 <= 17884 * S and m2_proved[1] * 1000 < r2_cfg.m_cap_milli * S, ("r2_total_proved_17884", m2_proved))
    need(
        m2_cons[1] * 10**7 <= 19059175 * S and m2_cons[1] * 1000 < r2_cfg.m_cap_milli * S,
        ("r2_total_cons_19059175", m2_cons),
    )

    return {
        "near_final_hi": near_final_hi,
        "far_tot_hi": far_tot[1],
        "regime2_proved_hi": m2_proved[1],
        "regime2_cons_hi": m2_cons[1],
    }


def verify_final_usable_margin(scale, zero_info, minor_max_hi, rep_cap_milli=3):
    """Verify exact repetition bound < 10^-11 < 0.003 and positive usable weight > 0.073*E*x^2 > 0.051*x^2."""
    l_d = iv_log_int(D_CUT)
    need(l_d[1] < 43 * S, ("log_D_43", l_d))
    num_rep = iv_mul(iv_mul(iv_frac(696, 100), iv_frac(437, 160)), iv_pow_int(l_d, 3))
    den_rep = iv_mul(scale["e_iv"], iv_int(scale["x_lo"]))
    need(num_rep[1] * (10**11) < den_rep[0], ("rep_bound_1e11", num_rep, den_rep))

    rep_cap = (rep_cap_milli * S) // 1000
    net_main_lo = zero_info["net_main_lo"]
    need(net_main_lo > minor_max_hi + rep_cap, ("usable_margin_positive", net_main_lo, minor_max_hi, rep_cap))
    margin_e = net_main_lo - minor_max_hi - rep_cap
    need(margin_e * 1000 > 73 * S, ("usable_margin_0073", margin_e))
    margin_x2 = (margin_e * scale["e_iv"][0]) // S
    need(margin_x2 * 1000 > 51 * S, ("usable_margin_0051_x2", margin_x2))
    return {"margin_e_lo": margin_e, "margin_x2_lo": margin_x2}


# ---------------------------------------------------------------------------
# 10. Calibrated negative controls
# ---------------------------------------------------------------------------

def expect_failure(fn, expected_tag, label):
    """Run real verification function `fn` and verify via `need()` it raises SystemExit/ValueError with `expected_tag`."""
    failed = False
    msg = ""
    try:
        fn()
    except (SystemExit, ValueError) as exc:
        failed = True
        msg = str(exc)
    need(failed, ("plant_did_not_fail", label))
    need(expected_tag in msg, ("plant_wrong_error", label, expected_tag, msg))
    print("REJECTED_MUTATION:", label, "->", msg)


def test_planted_failures(ctx):
    """Mutate selected inputs or proposed bounds and check the rejection reason."""
    pi_iv = ctx["pi_iv"]
    gamma_iv = ctx["gamma_iv"]
    scale = ctx["scale"]
    rodrigues = ctx["rodrigues"]
    zero_info = ctx["zero_info"]
    lambda_info = ctx["lambda_info"]
    ms_info = ctx["ms_info"]
    rest_info = ctx["rest_info"]
    c_half_info = ctx["c_half_info"]
    c25_info = ctx["c25_info"]
    r1_t1_info = ctx["r1_t1_info"]
    r1_bounds = ctx["r1_bounds"]
    near_t1_info = ctx["near_t1_info"]
    far_t1_info = ctx["far_t1_info"]

    expect_failure(lambda: verify_parity_cells(small_ppm=100), "parity_cell", "parity_small")
    expect_failure(lambda: verify_parity_cells(full_ppm=1000), "parity_cell", "parity_full")
    expect_failure(lambda: verify_bmor(stop=420 * 10**18), "bmor_error", "bmor_range")
    expect_failure(lambda: verify_bmor(shift=34), "bmor_shift", "bmor_shift")
    expect_failure(lambda: verify_helfgott(coeff=2200), "weighted_margin", "helfgott_weight")
    expect_failure(lambda: verify_helfgott(bad_count=9), "count_margin", "helfgott_count")
    expect_failure(lambda: verify_c_half(plant=True), "table_den", "inward_table_denominator")

    expect_failure(
        lambda: verify_seed_and_base(seed=frozenset({3, 5, 7, 13})),
        "stage1_exclusions",
        "mutated_seed_3_5_7_13",
    )
    expect_failure(
        lambda: verify_seed_and_base(seed=frozenset({3, 5, 7, 19})),
        "stage1",
        "mutated_seed_3_5_7_19",
    )

    # 3. Non-distinct triple allowance leaks 13 and 17 into stage 1:
    expect_failure(
        lambda: verify_seed_and_base(require_distinct=False),
        "stage1_exclusions",
        "non_distinct_triples",
    )

    # 4-5. Forbidden prime 17: dropping 17 fails greedy triple search at p=17; injecting 17 leaks into stage 1:
    expect_failure(
        lambda: verify_seed_and_base(forbidden=frozenset({2, 13})),
        "('base_triple_missing', 17)",
        "forbidden_prime_17_base_search",
    )
    expect_failure(
        lambda: verify_seed_and_base(seed=frozenset({3, 5, 7, 11, 17})),
        "stage1_exclusions",
        "forbidden_prime_leak_17_seed",
    )

    # 6-7. Ramanujan non-coprime leak on both exact recurrence and outward-interval trig sum:
    expect_failure(
        lambda: verify_ramanujan_sums(q_max=20, trig_q_max=10, test_ns=(3,), require_coprime=False, pi_iv=pi_iv),
        "('ramanujan_exact_recurrence', 3, 3, 2)",
        "ramanujan_noncoprime_recurrence",
    )
    expect_failure(
        lambda: verify_ramanujan_sums(
            q_max=10,
            trig_q_max=6,
            test_ns=(3,),
            require_coprime=False,
            run_recurrence=False,
            pi_iv=pi_iv,
        ),
        "('ramanujan_trig_real', 3, 3, -1,",
        "ramanujan_noncoprime_trig",
    )

    # 8-9. Sign flip and parity flip in singular-series coefficient extraction:
    expect_failure(
        lambda: verify_singular_series_extraction(q_max=100, n_ref=40009, extraction_sign=-1),
        "('coeff_extraction_sign', 1, -1, 1)",
        "coeff_extraction_sign_flip",
    )
    expect_failure(
        lambda: verify_singular_series_extraction(q_max=100, n_ref=40009, mu_power=2),
        "('coeff_extraction_sign', 2, -1, 1)",
        "coeff_extraction_parity_flip",
    )

    # 10. Wrong scale x:
    expect_failure(
        lambda: verify_phase_support_scale(scale_num=91, scale_den=160, pi_iv=pi_iv),
        "scale_centering_ratio",
        "wrong_scale_x",
    )

    # 11. Support violation (eps0 = 0.13 pushes supp(w) down to 0):
    expect_failure(
        lambda: verify_phase_support_scale(eps0_num=13, eps0_den=100, pi_iv=pi_iv),
        "support_w_nonpositive",
        "support_low_leak",
    )

    # 12. Broken D endpoint off-by-one (p_max = D_CUT + 5 hits d = D_CUT at r = 226, a = 5):
    expect_failure(
        lambda: verify_seed_and_base(p_max=D_CUT + 5),
        "D_endpoint",
        "broken_D_endpoint_off_by_one",
    )

    # 13. Violated Platt conductor height at exactly q = 400000:
    expect_failure(
        lambda: verify_platt_heights_only(even_lin=201, even_const=37100000),
        "('platt_even_q', 400000,",
        "violated_platt_height_q_400000",
    )

    # 14. Broken Regime I / Regime II overlap:
    expect_failure(
        lambda: verify_regime_overlap(
            RegimeIConfig(z_end_num=131, z_end_den=100),
            RegimeIIConfig(),
        ),
        "regime1_2_overlap",
        "broken_regime1_2_overlap",
    )

    # 15-16. Inward-rounded interval and inverted interval:
    expect_failure(
        lambda: iv_verify_rational((S // 3, S // 3), 1, 3, "inward_round_1_3"),
        "not_outward",
        "inward_rounded_upper_bound",
    )
    expect_failure(
        lambda: iv_mul((S // 3 + 1, S // 3), (S, S)),
        "iv_mul_x",
        "inward_inverted_interval",
    )

    # 17. Violated 2*atan(20/3) lower bound claim (>= 2.844):
    expect_failure(
        lambda: verify_atan_zero_count_bound(claimed_lower=iv_frac(2844, 1000), pi_iv=pi_iv),
        "atan_invalid_lower_bound",
        "violated_atan_lower_2844",
    )

    # 18. Insufficient height T = 10^6 in Eq. (13) (4-IBP high-zero tail exceeds 0.001):
    expect_failure(
        lambda: verify_eq13_pw_energy(scale, rodrigues, t_height=10**6),
        "eq13_total_err_0001",
        "violated_eq13_height_1e6",
    )

    # 19. Violated sharp q = 1 bound with insufficient sqrt(x) = 10^8:
    expect_failure(
        lambda: verify_q1_bounds(
            scale,
            rodrigues,
            zero_info["two_atan"],
            zero_info["pp_factor"],
            pi_iv,
            x_sqrt_override=iv_int(10**8),
        ),
        "q1_pw_err_1e6",
        "violated_q1_pw_bound",
    )

    # 20-21. Genuine 1/E energy normalization mutations in net_main_lo (both pass unnormalized, fail 1/E-normalized):
    expect_failure(
        lambda: compute_net_main_lo(
            scale["raw_main_lo"],
            scale["ss_iv"],
            iv_frac(35, 10**7),
            scale["e_iv"],
            zero_info["repl_err"],
            zero_info["h_mid_cost"],
        ),
        "tail16_ss_norm_1e5",
        "tail16_energy_norm_gap_1e5",
    )
    expect_failure(
        lambda: compute_net_main_lo(
            scale["raw_main_lo"],
            scale["ss_iv"],
            iv_frac(65, 10**5),
            scale["e_iv"],
            zero_info["repl_err"],
            zero_info["h_mid_cost"],
            tail_cap_1e5=1000,
        ),
        "net_main_2101",
        "net_main_energy_norm_2101",
    )

    # 22-24. Live divisor quadratic evaluation mutations across Regime I, Regime II near, and Regime II far:
    expect_failure(
        lambda: verify_divisor_mean_square(c1_override=iv_frac(260, 100), gamma_iv=gamma_iv, pi_iv=pi_iv),
        "beta_regime1_9031",
        "violated_divisor_r1_quadratic",
    )
    expect_failure(
        lambda: verify_divisor_mean_square(c1_r2n_override=iv_frac(320, 100), gamma_iv=gamma_iv, pi_iv=pi_iv),
        "beta_regime2_near_6230",
        "violated_divisor_r2_near_quadratic",
    )
    expect_failure(
        lambda: verify_divisor_mean_square(c1_r2f_override=iv_frac(280, 100), gamma_iv=gamma_iv, pi_iv=pi_iv),
        "beta_regime2_far_7270",
        "violated_divisor_r2_far_quadratic",
    )

    # 25. Violated Regime I M-integral cap (0.000217 < 0.00021767 at exact exp(41.828)):
    expect_failure(
        lambda: verify_regime1_k2_bound(
            RegimeIConfig(),
            scale,
            ms_info,
            r1_t1_info,
            k2_m_bound_override=iv_frac(217, 10**6),
        ),
        "r1_k2_m_bound",
        "violated_r1_k2_m_000217",
    )

    # 26-27. Regime I Type I non-discard propagation into floor_const and live 64-cell sweep:
    expect_failure(
        lambda: verify_regime1_k2_bound(
            RegimeIConfig(),
            scale,
            ms_info,
            {
                "floor_1": r1_t1_info["floor_1"],
                "near_r_hi": r1_t1_info["near_r_hi"],
                "far_t1": iv_frac(170, 10**5),
            },
        ),
        "r1_floor_const_actual",
        "violated_r1_type1_nondiscard_far",
    )
    expect_failure(
        lambda: verify_regime1_sweep(
            RegimeIConfig(i_near_1e4=70),
            r1_bounds,
            {
                "floor_1": r1_t1_info["floor_1"],
                "near_r_hi": (69 * S) // 10**4,
                "far_t1": r1_t1_info["far_t1"],
            },
            zero_info,
            rest_info,
            c_half_info,
        ),
        "('regime1_sweep', 0,",
        "violated_r1_sweep_live_propagation",
    )

    # 28. Violated restoration totient coefficient (5.6 + 0.25j instead of 5.808 + 0.104j):
    expect_failure(
        lambda: verify_restoration_bound(
            scale["e_iv"],
            a_coeff_override=iv_frac(56, 10),
            b_coeff_override=iv_frac(25, 100),
        ),
        "restore_a_coeff_too_small",
        "violated_restoration_coeff_5_6",
    )

    # 29. e^17 tail double-scaling mutation (dividing by S twice -> ~0.0000158 instead of ~0.14696):
    e17_bug = iv_exp_pos(17, 1)
    buggy_pow25 = iv_fifth_sq(up(R_MAJ * S, e17_bug[0]), S)
    expect_failure(
        lambda: verify_c25_tail_bound(
            R_MAJ,
            c25_info["c_star_25"],
            c25_info["a_e17"],
            c25_info["den_tail_r2"],
            pow25_override=buggy_pow25,
        ),
        "c25_tail_double_scale_defect",
        "c25_tail_double_scaling_bug",
    )

    # 30. d = 467197 harmonic slack violation (0.59 slack fails at d = 467197):
    expect_failure(
        lambda: verify_lambda_harmonic_bound(slack_num=59, slack_den=100, gamma_iv=gamma_iv, pi_iv=pi_iv),
        "d467197_slack_violation",
        "d467197_slack_059_violation",
    )

    # 31. D = 870870 omega(D) = 7 false lower bound c_D >= 2.599 (true min in [2.542927, 2.542928]):
    expect_failure(
        lambda: verify_omega7_minimal_cd(
            c_half_info,
            c_d_min_override=iv_frac(2599, 1000),
            gamma_iv=gamma_iv,
        ),
        "omega7_c_D_min_violation",
        "omega7_c_D_2599_violation",
    )

    # 32-33. Invalid Regime II log V lower bounds (15.682h near and 16.182h far pass at h=1, fail at h=2):
    expect_failure(
        lambda: verify_regime2_log_v_bounds(near_slope_milli=15682, near_const_iv=(0, 0)),
        "r2_logV_near_invalid_at_h2",
        "r2_logV_near_15682h_h2",
    )
    expect_failure(
        lambda: verify_regime2_log_v_bounds(far_slope_milli=16182, far_const_iv=(0, 0)),
        "r2_logV_far_invalid_at_h2",
        "r2_logV_far_16182h_h2",
    )

    # 34. Resonant q = 200003 mutation without signed cancellation (diverges past 0.012 at L = 5000):
    expect_failure(
        lambda: verify_regime2_near_type1(pi_iv=pi_iv, use_signed_cancellation=False, l_test=5000),
        "r2_near_type1_q200003_cap",
        "r2_resonant_q200003_uncancelled",
    )

    # 35-36. Derived Regime II Far Type I (21c) mutations (shrunk B_0 = e^15 and tight 7e-5 cap):
    expect_failure(
        lambda: verify_regime2_far_type1(pi_iv=pi_iv, r_exp_milli=15000),
        "r2_far_t1_k0_26e6",
        "r2_far_type1_shrunk_B0",
    )
    expect_failure(
        lambda: verify_regime2_far_type1(pi_iv=pi_iv, cap_1e5=7),
        "r2_far_t1_00009",
        "r2_far_type1_tight_cap",
    )

    # 37-38. Parameter-driven nonvacuous Regime II decay rate violations (Near and Far):
    expect_failure(
        lambda: verify_regime2_decay_rates(RegimeIIConfig(near_log_v_slope_milli=14500)),
        "r2_near_h_gt_1_decay",
        "r2_near_decay_rate_violation",
    )
    expect_failure(
        lambda: verify_regime2_decay_rates(RegimeIIConfig(far_log_v_slope_milli=12500)),
        "r2_far_h_decay_ge_6",
        "r2_far_decay_rate_violation",
    )

    # 39-40. Live Regime II uniformity mutations (shrunk overlap exponent and inflated near bound):
    expect_failure(
        lambda: verify_regime2_uniformity(
            RegimeIConfig(l0_num=54000, z_end_num=105),
            RegimeIIConfig(),
            zero_info,
            lambda_info,
            ms_info,
            near_t1_info,
            far_t1_info,
            c25_info,
            rest_info,
        ),
        "r2_mmid_pv_0071",
        "r2_overlap_exponent_pv_violation",
    )
    expect_failure(
        lambda: verify_regime2_uniformity(
            RegimeIConfig(),
            RegimeIIConfig(near_proved_milli=160),
            zero_info,
            lambda_info,
            ms_info,
            near_t1_info,
            far_t1_info,
            c25_info,
            rest_info,
        ),
        "r2_total_proved_17884",
        "r2_total_exceeds_cap",
    )

    # 41. Violated final usable margin (minor_max_hi = 2.105 > net_main - rep_cap):
    expect_failure(
        lambda: verify_final_usable_margin(scale, zero_info, minor_max_hi=(2105 * S) // 1000),
        "usable_margin_positive",
        "violated_usable_margin",
    )

    print("PASS: test_planted_failures (48 real-mutation controls)")



def verify_bmor(stop=415 * 10**18, shift=35):
    """Extreme arguments of t/log(t) on each side of the change in A."""
    d = D_CUT
    need(d // 2 > 8 * 10**9 and stop > 2*d, "bmor_range")
    need(shift > 2*17, "bmor_shift")
    need(221 == 13*17 and 192 == 12*16, "bmor_phi")

    def f(t):
        return iv_div(iv_int(t), iv_log_int(t))

    for width, a, b, lower, upper in (
        (d//2-shift, d, 2*d-shift, 10416 * 10**12, 336 * 10**12),
        (d-shift, stop-d, stop-shift, 20833 * 10**12, 20716 * 10**12),
    ):
        err = iv_div(iv_add(f(a), f(b)), iv_int(840))
        need(width > 192*lower and lower > upper, "bmor_main")
        need(err[1] < upper*S, ("bmor_error", b))


def verify_helfgott(coeff=2443, bad_count=8):
    n = 10**27
    log_n = F(6217, 100)
    lo, hi = iv_log_int(n)
    need(3*S < lo <= hi < log_n*S, "helfgott_log")
    c = F(165, 100)
    need(F(1079955, 10**6)**2 * F(1414, 1000) < c, "helfgott_norms")
    main_per_n = F(coeff*n, 10**7)
    bad_per_n = 3*c*(2*F(iv_log_int(221)[1], S)*log_n + log_n**2)
    need(main_per_n > 10**19 * bad_per_n, "weighted_margin")
    need(2*bad_count > 2*6+3 and main_per_n > 77*10**15 * bad_count*c*log_n**3,
         "count_margin")



# 11. Top-level driver (default -> FINITE_ONLY; --self-test -> PLANTS_CAUGHT)
# ---------------------------------------------------------------------------

def run_clean_checks():
    """Run all clean finite verification checks and return the verified context."""
    pi_iv = iv_pi()
    gamma_iv = iv_euler_gamma()
    print("PASS: first_principles_pi_and_gamma")

    base_info = verify_seed_and_base()
    print(
        "PASS: verify_seed_and_base (accepted =",
        base_info["accepted_count"],
        "witnesses =",
        base_info["witness_count"],
        "classes =",
        base_info["unit_classes"],
        "p_ex =",
        base_info["p_ex"],
        ")",
    )

    verify_bmor()
    verify_helfgott()
    print("PASS: BMOR (2 ranges), Helfgott (>10^19 weighted, >7.7*10^16 unweighted)")
    verify_ramanujan_sums(pi_iv=pi_iv)
    print("PASS: verify_ramanujan_sums")

    scale = verify_phase_support_scale(pi_iv=pi_iv)
    print("PASS: verify_phase_support_scale")

    rodrigues = verify_rodrigues_and_vdc(pi_iv=pi_iv)
    print("PASS: verify_rodrigues_and_vdc")

    zero_info = verify_platt_trudgian_and_zero_sums(scale, rodrigues, pi_iv=pi_iv, gamma_iv=gamma_iv)
    print("PASS: verify_platt_trudgian_and_zero_sums")
    print("PASS: 28 parity cells (small < 0.000122, full < 0.00133)")

    lambda_info = verify_lambda_harmonic_bound(gamma_iv=gamma_iv, pi_iv=pi_iv)
    print("PASS: verify_lambda_harmonic_bound")

    ms_info = verify_divisor_mean_square(gamma_iv=gamma_iv, pi_iv=pi_iv)
    print("PASS: verify_divisor_mean_square")

    rest_info = verify_restoration_bound(scale["e_iv"])
    print("PASS: verify_restoration_bound")

    c_half_info = verify_c_half(gamma_iv=gamma_iv)
    print("PASS: verify_c_half")

    c25_info = verify_c_two_fifths(gamma_iv=gamma_iv)
    print("PASS: verify_c_two_fifths")
    print("PASS: 16 printed Case B rows (maxima < 0.58609818 and 0.37732255)")

    r1_t1_info = verify_regime1_type1_and_bilinear()
    print("PASS: verify_regime1_type1_and_bilinear")

    r1_cfg = RegimeIConfig()
    r2_cfg = RegimeIIConfig()

    r1_bounds = verify_regime1_k2_bound(r1_cfg, scale, ms_info, r1_t1_info)
    r1_res = verify_regime1_sweep(r1_cfg, r1_bounds, r1_t1_info, zero_info, rest_info, c_half_info)
    print("PASS: verify_regime1_sweep")

    near_t1_info = verify_regime2_near_type1(pi_iv=pi_iv)
    print("PASS: verify_regime2_near_type1")

    far_t1_info = verify_regime2_far_type1(pi_iv=pi_iv)
    print("PASS: verify_regime2_far_type1")

    r2_res = verify_regime2_uniformity(
        r1_cfg,
        r2_cfg,
        zero_info,
        lambda_info,
        ms_info,
        near_t1_info,
        far_t1_info,
        c25_info,
        rest_info,
    )
    print("PASS: verify_regime2_uniformity")

    minor_max_hi = max(
        r1_res["regime1_worst_hi"],
        r2_res["regime2_proved_hi"],
        r2_res["regime2_cons_hi"],
    )
    need(minor_max_hi * 1000 < 2025 * S, ("global_minor_cap_2025", minor_max_hi))
    margin_info = verify_final_usable_margin(scale, zero_info, minor_max_hi)
    print("PASS: verify_final_usable_margin")

    return {
        "pi_iv": pi_iv,
        "gamma_iv": gamma_iv,
        "scale": scale,
        "rodrigues": rodrigues,
        "zero_info": zero_info,
        "lambda_info": lambda_info,
        "ms_info": ms_info,
        "rest_info": rest_info,
        "c_half_info": c_half_info,
        "c25_info": c25_info,
        "r1_t1_info": r1_t1_info,
        "r1_bounds": r1_bounds,
        "near_t1_info": near_t1_info,
        "far_t1_info": far_t1_info,
        "minor_max_hi": minor_max_hi,
        "net_main_lo": zero_info["net_main_lo"],
        "margin_e_lo": margin_info["margin_e_lo"],
        "margin_x2_lo": margin_info["margin_x2_lo"],
    }


def main():
    args = sys.argv[1:]
    if len(args) == 0:
        run_clean_checks()
        print("FINITE_ONLY")
        return
    need(args == ["--self-test"], ("invalid_cli_args", args))
    ctx_before = run_clean_checks()
    print("PASS: clean_calibration_before")
    test_planted_failures(ctx_before)
    ctx_after = run_clean_checks()
    need(
        ctx_after["net_main_lo"] == ctx_before["net_main_lo"]
        and ctx_after["minor_max_hi"] == ctx_before["minor_max_hi"]
        and ctx_after["margin_e_lo"] == ctx_before["margin_e_lo"]
        and ctx_after["margin_x2_lo"] == ctx_before["margin_x2_lo"],
        ("calibration_drift", ctx_before["margin_e_lo"], ctx_after["margin_e_lo"]),
    )
    print("PASS: clean_calibration_after")
    print("PLANTS_CAUGHT")


if __name__ == "__main__":
    main()
