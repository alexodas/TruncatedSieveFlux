"""Finite exact checks for the M008 working note. Python 3.10+, standard library."""

from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, lcm


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def coefficients(limit, overrides):
    """Use the Möbius sign at each prime unless its sign has been supplied."""
    a = [0, 1]
    for n in range(2, limit + 1):
        p = next(d for d in range(2, n + 1) if n % d == 0)
        a.append(0 if (n // p) % p == 0 else overrides.get(p, -1) * a[n // p])
    return a


def kernel(n, d):
    return F(gcd(n, d)**2 - 1, 12 * n * d)


def jump(a, n):
    """Variance increment from the last row and column of the GCD matrix."""
    cross = sum(a[d] * kernel(n, d) for d in range(1, n))
    return a[n]**2 * kernel(n, n) + 2 * a[n] * cross


def weight(a, n, r):
    return sum(a[d] * F(gcd(n, d)**2 - 1, d) for d in range(1, r + 1))


def check_columns():
    a = coefficients(512, {})
    count = 0
    for n in range(2, 513, 2):
        w = F(0)
        for r in range(2, 257):
            w += a[r] * F(gcd(n, r)**2 - 1, r)
            assert w
            if r >= 10:
                q = next(q for q in range(r // 2, r // 4, -1) if prime(q))
                assert 2 * q <= r < 4 * q
                third = 3 * q <= r
                if n % q == 0:
                    residue = 1 if third else 3
                else:
                    residue = 25 if third and n % 3 == 0 else 9
                x = 6 * q * w
                assert x.denominator % q
                assert (x.numerator - residue * x.denominator) % q == 0
            count += 1
    print("Nonzero column weights, including modular checks for R >= 10:", count)


def check_periods():
    a = coefficients(12, {})
    period = lcm(*range(1, 13))
    # Scale centered rows by 2 times the period to work with integers.
    row = [0] * period
    rows = [row]
    for n in range(1, 13):
        row = [
            v + a[n] * (2 * (m % n) - n + 1) * (period // n)
            for m, v in enumerate(row)
        ]
        assert sum(row) == 0
        rows.append(row)

    def cov(n, r):
        return F(sum(x * y for x, y in zip(rows[n], rows[r])), 4 * period**3)

    for n in range(1, 13):
        assert cov(n, n) - cov(n - 1, n - 1) == jump(a, n)
        for r in range(2, 13):
            delta = cov(n, r) - cov(n - 1, r)
            assert 12 * n * delta == a[n] * weight(a, n, r)
            if n % 2 == 0:
                k = n // 2
                assert -24 * k * delta / weight(a, n, r) == -a[n]
                if gcd(k, lcm(*range(1, r + 1))) == 1:
                    assert k * delta / cov(2, r) == a[k]
    print("Direct complete-period comparison for cutoffs 1 to 12, T =", period)


def decode_signs(primes, samples):
    signs = {}
    for p, sample in zip(primes, samples, strict=True):
        # The unknown prime signs at or above p have no effect before 2p.
        trial = coefficients(2 * p, signs)
        previous = sum(jump(trial, n) for n in range(1, 2 * p))
        odd_sum = sum(F(trial[i], i) for i in range(1, p, 2))
        signs[p] = (16 * p**2 * (sample - previous) - 1) / (2 * p * odd_sum)
    return signs


def check_signs():
    primes = [p for p in range(3, 24, 2) if prime(p)]
    seen = set()
    for values in product([-1, 1], repeat=len(primes)):
        hidden = dict(zip(primes, values))
        a = coefficients(46, hidden)
        v = [F(0)]
        for n in range(1, 47):
            v.append(v[-1] + jump(a, n))
        samples = tuple(v[2 * p] for p in primes)
        assert samples not in seen
        seen.add(samples)
        assert decode_signs(primes, samples) == hidden
    print("Distinct diagonal records decoded for prime sign choices through 23:", len(seen))


def check_precision():
    count = 0
    for p in range(13, 53):
        if not prime(p):
            continue
        u, v = next(
            (u, v)
            for u in range(p // 2 + 1, p) if prime(u)
            for v in range(u + 1, p) if prime(v) and 5 * p * (v - u) > u * v
        )
        print(f"p = {p}, pair = ({u}, {v})")
        for kind in range(4):
            signs = {q: 1 for q in range(3, p + 1, 2) if q % 4 == kind or kind == 0}
            a = coefficients(p * v, signs)
            values = []
            for ell in (u, v):
                n = p * ell
                partial = sum(F(a[i], i) for i in range(1, p) if i % ell)
                values.append(abs(partial))
                earlier = sum(F(a[i], i) for i in range(1, ell))
                contribution = 2 * p * (ell**2 - 1) * a[p] * partial
                known = n**2 - 1 + 2 * ell * (p**2 - 1) * a[ell] * earlier
                assert 12 * n**2 * jump(a, n) == known + contribution
                count += 1
            assert max(values) > F(1, 10 * p)
    print("Exact two-prime variance identities:", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the arithmetic checks are active.")
    check_periods()
    check_columns()
    check_signs()
    check_precision()
