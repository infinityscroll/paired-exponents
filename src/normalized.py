#!/usr/bin/env python3
"""Independent verification of the normalized BH maps, including Feng--Li (4.2).

Python 3.10+, no external packages. K = F_p[T]/(f), F = K[w]/(w^2 - T).
Represent K by integers with base-p polynomial digits and F by pairs over K.
The actual multiplication is evaluated using the trace formula (2.1).
The checks verify both directions d <-> ell-d on all prime-field basis pairs.
"""

from functools import lru_cache
from itertools import product
from math import gcd


def factors(n):
    r = 2
    while r * r <= n:
        if n % r == 0:
            yield r
            while n % r == 0:
                n //= r
        r += 1
    if n > 1:
        yield n


class Extension:
    """K with a primitive T, and its quadratic extension by w with w^2 = T."""

    def __init__(self, p, m):
        self.p, self.m, self.Q = p, m, p**m
        self.powers = tuple(p**i for i in range(m))
        self.basis = tuple((t, 0) for t in self.powers) + tuple(
            (0, t) for t in self.powers
        )
        self.t = p
        self.w = (0, 1)
        order = self.Q - 1
        tests = [order // r for r in factors(order)]
        # If T has order Q-1 then all nonzero elements are units.
        for f in range(1, self.Q):
            if not f % p:
                continue
            self.red = [(j, c) for j, c in enumerate(self.unpack(f)) if c]
            if self.power(p, order) == 1 and all(self.power(p, u) != 1 for u in tests):
                self.f = f  # the modulus is T^m + f(T)
                break
        else:
            raise ValueError("primitive polynomial search failed")
        # bar(w) = -w and beta = 1/w.
        self.beta = (0, self.power(self.t, -1))

    def unpack(self, x):
        return tuple(x // t % self.p for t in self.powers)

    def add(self, *args):
        return sum(
            sum(c) % self.p * t
            for c, t in zip(zip(*map(self.unpack, args)), self.powers)
        )

    def neg(self, x):
        return sum((-c) % self.p * t for c, t in zip(self.unpack(x), self.powers))

    def mul(self, x, y):
        if not x or not y:
            return 0
        # Horner's rule modulo the monic polynomial.
        z = [0] * self.m
        ys = self.unpack(y)
        for c in reversed(self.unpack(x)):
            h = z.pop() % self.p
            z.insert(0, 0)
            if h:
                for i, a in self.red:
                    z[i] -= h * a
            if c:
                for i, a in enumerate(ys):
                    z[i] += c * a
        return sum(c % self.p * t for c, t in zip(z, self.powers))

    def power(self, x, n):
        if n < 0:
            if not x:
                raise ZeroDivisionError
            n %= self.Q - 1
        z = 1
        while n:
            if n & 1:
                z = self.mul(z, x)
            n //= 2
            if n:
                x = self.mul(x, x)
        return z

    def plus(self, x, y):
        return (self.add(x[0], y[0]), self.add(x[1], y[1]))

    def scale(self, a, x):
        return (self.mul(a, x[0]), self.mul(a, x[1]))

    def times(self, x, y):
        a, b = x
        c, d = y
        return (
            self.add(self.mul(a, c), self.mul(self.t, self.mul(b, d))),
            self.add(self.mul(a, d), self.mul(b, c)),
        )

    def bar(self, x):
        return (x[0], self.neg(x[1]))

    def frobenius(self, s):
        """s is an odd power of p. Thus w^s = w * T^((s-1)/2)."""
        rho = self.power(self.t, (s - 1) // 2)

        @lru_cache(maxsize=1024)
        def apply(x):
            return self.power(x[0], s), self.mul(rho, self.power(x[1], s))

        return apply

    def bh(self, x, y, phi):
        add, mul, bar = self.plus, self.times, self.bar
        a = add(mul(bar(x), y), mul(x, bar(y)))
        z = mul(self.beta, add(mul(x, phi(y)), mul(phi(x), y)))
        return add(a, mul(self.w, add(z, bar(z))))

    def rank(self, cols):
        """Rank over the prime field of the matrix of a linear map on F."""
        pivots = {}
        for x, y in cols:
            row = self.unpack(x) + self.unpack(y)
            for j in range(len(row)):
                if row[j] == 0:
                    continue
                if j not in pivots:
                    a = pow(row[j], -1, self.p)
                    pivots[j] = tuple(a * c % self.p for c in row)
                    break
                row = tuple((c - row[j] * b) % self.p for c, b in zip(row, pivots[j]))
        return len(pivots)


def check(f, q, ell, d):
    assert ell % 2 == 0 and 0 < d < ell and gcd(d, ell) == 1
    Q, sigma, tau = q**ell, q**d, q ** (ell - d)
    assert f.Q == Q
    add, mul, neg, power = f.add, f.mul, f.neg, f.power
    half = (f.p + 1) // 2
    minus_one = neg(1)
    # g generates F_{q^2}^*. The chosen k has order 2(q+1), so k is outside F_q.
    g = power(f.t, (Q - 1) // (q**2 - 1))
    xi = power(g, (q + 1) // 2)
    k = power(g, (q - 1) // 2)
    invk = power(k, -1)
    assert power(xi, q) == neg(xi) and xi
    assert power(k, q + 1) == minus_one and power(k, q) != k
    assert f.times(f.beta, f.w) == (1, 0)
    assert f.frobenius(Q)(f.beta) == f.bar(f.beta) == f.scale(minus_one, f.beta)
    # beta^(Q-1) = -1, and (-1)^((Q+1)/2) = -1.
    assert Q % 4 == 1
    assert f.frobenius(Q * sigma)((xi, 0)) == (neg(xi), 0)
    assert f.times(f.beta, (neg(xi), 0)) == f.times(f.bar(f.beta), (xi, 0))

    rho_sigma = power(f.t, (sigma - 1) // 2)
    rho_tau = power(f.t, (tau - 1) // 2)
    assert mul(power(rho_sigma, tau), rho_tau) == minus_one
    xk = mul(xi, k)
    out = neg(mul(xi, rho_tau))

    def M(x):
        return (x[0], mul(k, x[1]))

    def N(x):
        return (mul(xk, x[0]), mul(xi, x[1]))

    def L(z):
        return (mul(xk, z[0]), mul(out, power(z[1], tau)))

    a = mul(mul(xi, half), add(k, invk))
    b = mul(half, add(k, neg(invk)))
    assert a and b and power(a, q) == a and power(b, q) == b
    eta = mul(xi, xi)
    assert add(mul(a, a), neg(mul(mul(b, b), eta))) == eta
    assert power(eta, (q - 1) // 2) == minus_one

    def R(x):
        return f.plus(f.scale(a, x), f.scale(mul(b, xi), f.bar(x)))

    # In the two coefficient equations after Lemma 4.8, i=0, beta*w=1,
    # B=b_0, C=b_m and a_{m-ed}-a_{2m-ed} = -xi.
    B = mul(mul(xi, half), add(k, 1))
    C = mul(mul(xi, half), add(k, minus_one))
    assert (
        B and C and power(B, tau) == neg(mul(C, invk)) and power(C, tau) == mul(B, invk)
    )
    lhs1 = mul(neg(xi), power(a, tau))
    lhs2 = mul(neg(xi), power(mul(b, xi), tau))
    rhs1 = add(mul(power(B, tau), C), neg(mul(power(C, Q * tau), power(B, Q))))
    rhs2 = add(power(C, tau + 1), neg(power(B, Q * (tau + 1))))
    assert lhs1 == rhs1 == neg(mul(xi, a)) != 0
    assert lhs2 == rhs2 == mul(eta, b) != 0

    phi, psi = f.frobenius(sigma), f.frobenius(tau)
    for op in (M, N, L, R):
        assert f.rank(map(op, f.basis)) == 2 * f.m
    for x in f.basis:
        assert M(R(x)) == N(x) == f.plus(f.scale(B, x), f.scale(C, f.bar(x)))
        zplus = f.plus(x, f.bar(x))
        zminus = f.plus(x, f.scale(minus_one, f.bar(x)))
        assert L(x) == f.plus(
            f.scale(mul(half, xk), zplus), f.scale(neg(mul(half, xi)), psi(zminus))
        )
    for x, y in product(f.basis, repeat=2):
        assert L(f.bh(x, y, phi)) == f.bh(M(x), N(y), psi)
        assert L(f.bh(R(x), y, phi)) == f.bh(N(x), N(y), psi)
    print(
        f"q={q} ell={ell} d={d} p={f.p} m={f.m} f={f.f} "
        f"xi={xi} k={k} a={a} b={b} det={eta} eqs={lhs1},{lhs2} pairs={len(f.basis)**2}"
    )
    return len(f.basis) ** 2


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    cases = pairs = 0
    for p, e in ((3, 1), (5, 1), (7, 1), (3, 2)):
        for ell in (2, 4, 6):
            f = Extension(p, e * ell)
            for d in range(1, ell):
                if gcd(d, ell) == 1:
                    pairs += check(f, p**e, ell, d)
                    cases += 1
    print(
        f"PASS {cases} parameter triples, {pairs} basis pairs per identity, "
        f"{2 * pairs} bilinear tests, {2 * cases} nonzero coefficient checks"
    )


if __name__ == "__main__":
    main()
