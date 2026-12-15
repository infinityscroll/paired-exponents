"""Construct a BH isotopism over a finite field of odd characteristic.

For p an odd prime, q=p**e and even ell, print linear maps carrying the
exponent d to ell-d. Trial division and a primitive-polynomial search make
this most suitable for modest parameters. No field-size lookup tables.
"""

from argparse import ArgumentParser
from math import gcd
from itertools import product


def primes(n):
    j = 2
    while j * j <= n:
        if n % j == 0:
            yield j
            while n % j == 0:
                n //= j
        j = 3 if j == 2 else j + 2
    if n > 1:
        yield n


def solve(a, b, n):
    """A least nonnegative solution of a x = b modulo n."""
    g = gcd(a, n)
    if b % g:
        raise ValueError("Unsolvable congruence")
    return (b // g) * pow(a // g, -1, n // g) % (n // g)


class Field:
    def __init__(self, p, n, modulus=None):
        self.p = p
        self.n = n
        self.basis = [p**i for i in range(n)]
        self.size = p**n
        self.order = self.size - 1
        self.generator = p
        factors = list(primes(self.order))
        # The integer f stands for the monic polynomial X^n plus the
        # polynomial with the base-p digits of f as coefficients.
        for f in range(1, self.size) if modulus is None else [modulus]:
            if f % p == 0 or not 0 < f < self.size:
                continue
            self.modulus = f
            self.red = [(j, -v) for j, v in enumerate(self.unpack(f)) if v]
            if self.power(p, self.order) == 1 and all(
                self.power(p, self.order // t) != 1 for t in factors
            ):
                return
        raise ValueError("A primitive modulus is required")

    def unpack(self, x):
        return [(x // j) % self.p for j in self.basis]

    def pack(self, v):
        return sum((x % self.p) * j for x, j in zip(v, self.basis))

    def add(self, x, y):
        return self.pack(a + b for a, b in zip(self.unpack(x), self.unpack(y)))

    def sub(self, x, y):
        return self.pack(a - b for a, b in zip(self.unpack(x), self.unpack(y)))

    def mul(self, x, y):
        if not x or not y:
            return 0
        c = [0] * (2 * self.n - 1)
        b = self.unpack(y)
        for i, a in enumerate(self.unpack(x)):
            if a:
                for j, v in enumerate(b):
                    c[i + j] += a * v
        for j in range(len(c) - 1, self.n - 1, -1):
            v = c[j] % self.p
            if v:
                for i, w in self.red:
                    c[j - self.n + i] += w * v
        return self.pack(c)

    def times(self, *terms):
        v = 1
        for t in terms:
            v = self.mul(v, t)
        return v

    def power(self, x, t):
        if t < 0:
            if x == 0:
                raise ZeroDivisionError
            t %= self.order
        z = 1
        while t:
            if t & 1:
                z = self.mul(z, x)
            t //= 2
            if t:
                x = self.mul(x, x)
        return z

    def g(self, j):
        return self.power(self.generator, j % self.order)

    def frobenius(self, degree):
        columns = [
            self.unpack(self.power(x, self.p ** (degree % self.n))) for x in self.basis
        ]
        rows = list(zip(*columns))

        def apply(x):
            v = self.unpack(x)
            return self.pack(sum(a * b for a, b in zip(v, r)) for r in rows)

        return apply

    def rank(self, columns):
        bas = {}
        for v in columns:
            row = self.unpack(v)
            for k in sorted(bas):
                row = [(a - row[k] * b) % self.p for a, b in zip(row, bas[k])]
            if any(row):
                k = next(j for j, x in enumerate(row) if x)
                bas[k] = [(x * pow(row[k], -1, self.p)) % self.p for x in row]
        return len(bas)


class Pair:
    def __init__(self, p, e, ell, d, b=1, modulus=None, logs=None):
        if p < 3 or p % 2 == 0 or next(primes(p)) != p:
            raise ValueError("p must be an odd prime")
        if e < 1 or ell < 2 or ell % 2 or not 0 < d < ell or gcd(ell, d) != 1:
            raise ValueError(
                "Require e positive, ell even, 0 < d < ell, gcd(ell,d) = 1"
            )
        if b % 2 == 0:
            raise ValueError("The beta exponent must be odd")
        self.q = q = p**e
        self.ell = ell
        self.d = d
        self.Q = Q = q**ell
        self.D = D = q**d
        self.F = f = Field(p, 2 * e * ell, modulus)
        self.beta = f.g(b)
        self.omega = f.g((Q + 1) // 2)
        self.bar = f.frobenius(e * ell)
        self.sigma = f.frobenius(e * d)
        self.back = f.frobenius(e * (ell - d))
        # Solve for w and then for u. The coefficient h has trace zero
        # over F_q in the quadratic subfield, which is contained in K.
        if logs is None:
            W = solve(1 + Q * D, b * Q * D * (1 - Q), f.order)
            U = solve(1 + D, b - b * Q * D - W * D, Q + 1)
            H = f.order // (2 * (q - 1))
        else:
            W, H, U = logs
        self.logs = (W, H, U)
        self.w, self.h, self.u = map(f.g, self.logs)
        w, h, u = self.w, self.h, self.u
        gamma = f.power(self.beta, Q * D)
        n = f.mul(w, self.bar(w))
        assert n != 1 and W % 2 == 0 and f.power(w, 1 + Q * D) == f.power(gamma, 1 - Q)
        assert self.bar(h) == h and f.add(self.sigma(h), h) == 0
        self.t = f.mul(h, f.sub(1, n))
        self.s1 = f.times(self.t, u, self.bar(u))
        self.s2 = f.times(
            self.t, gamma, self.sigma(w), u, self.sigma(u), f.power(self.beta, -1)
        )
        assert all(t and self.bar(t) == t for t in (self.s1, self.s2))
        self.c = self.bar(w)
        self.half = (p + 1) // 2
        self.inv2omega = f.power(f.mul(2, self.omega), -1)

    def M(self, x):
        f = self.F
        a = f.mul(self.u, x)
        return f.add(a, f.mul(self.c, self.bar(a)))

    def N(self, y):
        f = self.F
        a = f.mul(self.u, y)
        return f.mul(self.h, f.sub(a, f.mul(self.c, self.bar(a))))

    def L(self, z):
        f = self.F
        v = self.bar(z)
        x = f.mul(self.half, f.add(z, v))
        y = f.mul(self.inv2omega, f.sub(z, v))
        return f.add(f.mul(self.s1, x), f.mul(self.omega, self.back(f.mul(self.s2, y))))

    def bh(self, x, y, sigma):
        f = self.F
        a = f.add(f.mul(self.bar(x), y), f.mul(x, self.bar(y)))
        z = f.mul(self.beta, f.add(f.mul(x, sigma(y)), f.mul(y, sigma(x))))
        return f.add(a, f.mul(self.omega, f.add(z, self.bar(z))))

    def verify(self):
        f = self.F
        cols = [tuple(map(T, f.basis)) for T in (self.M, self.N, self.L)]
        assert all(f.rank(row) == f.n for row in cols)
        for x, y in product(f.basis, repeat=2):
            assert self.L(self.bh(x, y, self.sigma)) == self.bh(
                self.M(x), self.N(y), self.back
            ), (x, y)
        return cols


def main():
    parser = ArgumentParser(description=__doc__)
    for key in ("p", "e", "ell", "d"):
        parser.add_argument(key, type=int)
    parser.add_argument(
        "--beta-log", type=int, default=1, help="odd exponent of the primitive element"
    )
    parser.add_argument(
        "--modulus",
        type=int,
        help="integer encoding of the lower coefficients of a primitive monic polynomial",
    )
    parser.add_argument(
        "--certificate",
        action="store_true",
        help="Use the exact choices on page 2 for arguments 3 1 4 1.",
    )
    a = parser.parse_args()
    logs = None
    if a.certificate:
        if (a.p, a.e, a.ell, a.d, a.beta_log) != (3, 1, 4, 1, 1) or a.modulus not in (
            None,
            29,
        ):
            parser.error("--certificate is for 3 1 4 1 with beta-log 1 and modulus 29")
        a.modulus, logs = 29, (700, 4920, 2756)
    try:
        t = Pair(a.p, a.e, a.ell, a.d, a.beta_log, a.modulus, logs)
    except ValueError as exc:
        parser.error(str(exc))
    columns = t.verify()
    print("BH", t.q, t.ell, t.d, "to", t.ell - t.d)
    print(
        "p",
        a.p,
        "degree",
        t.F.n,
        "modulus",
        t.F.modulus,
        "beta",
        t.beta,
        "omega",
        t.omega,
    )
    print("w h u", t.w, t.h, t.u, "logs", *t.logs)
    print("s1 s2", t.s1, t.s2)
    for label, row in zip("MNL", columns):
        print(label, *row)
    print("Full rank maps. Verified", t.F.n**2, "basis pairs.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
