#!/usr/bin/env python3
"""Solve R(x)*y=x*T(y) over F_p from multiplication tables alone.

The only local dependency is normalized.py.  For any commutative product
such that A(x)=1*x is invertible, the equation at (1,1) forces R(1)=T(1)=z.
The equations at (x,1) and (1,y) then force R(x)=T(x)=A^{-1}(z*x).
The remaining constraints on z are linear over the prime field.
"""

from itertools import combinations
from math import gcd
from normalized import Extension


def image(matrix, x, p):
    return tuple(sum(a * b for a, b in zip(row, x)) % p for row in matrix)


def inverse(matrix, p):
    n = len(matrix)
    a = [list(row) + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        k = next(i for i in range(j, n) if a[i][j])
        a[j], a[k] = a[k], a[j]
        u = pow(a[j][j], -1, p)
        a[j] = [(b * u) % p for b in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [(b - a[i][j] * c) % p for b, c in zip(a[i], a[j])]
    assert all(row[:n] == [int(i == j) for j in range(n)] for i, row in enumerate(a))
    return [row[n:] for row in a]


def solution_dim(f, d, q):
    phi = f.frobenius(q**d)
    p, n = f.p, len(f.basis)

    def coord(x):
        return f.unpack(x[0]) + f.unpack(x[1])

    # matrices[i] is multiplication by the i-th prime-field basis element.
    matrices = [list(zip(*(coord(f.bh(x, y, phi)) for y in f.basis))) for x in f.basis]
    inv = inverse(matrices[0], p)
    units = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    rows = []
    for z in units:
        r = [image(inv, image(a, z, p), p) for a in matrices]
        assert r[0] == z
        row = []
        for i, j in combinations(range(n), 2):
            lhs = image(matrices[j], r[i], p)
            rhs = image(matrices[i], r[j], p)
            row.extend((a - b) % p for a, b in zip(lhs, rhs))
        rows.append(row)

    # Rank of the residual columns, stored transposed.
    pivots = {}
    for col in zip(*rows):
        v = list(col)
        for j, row in pivots.items():
            if v[j]:
                v = [(a - v[j] * b) % p for a, b in zip(v, row)]
        for j, x in enumerate(v):
            if x:
                k = pow(x, -1, p)
                pivots[j] = [(y * k) % p for y in v]
                break
    return n - len(pivots)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    count = 0
    for p, e in ((3, 1), (5, 1), (7, 1), (3, 2)):
        q = p**e
        for ell in range(2, 7):
            f = Extension(p, e * ell)
            # For all parities choose beta = v + w with nonsquare norm v^2 - T.
            for v in range(f.Q):
                norm = f.add(f.mul(v, v), f.neg(f.t))
                if f.power(norm, (f.Q - 1) // 2) == f.neg(1):
                    f.beta = (v, 1)
                    break
            else:
                raise ArithmeticError("no nonsquare beta")
            for d in range(1, ell):
                if (d + ell) % 2 and gcd(ell, d) == 1:
                    dim = solution_dim(f, d, q)
                    assert dim == 2 * e
                    print(
                        f"q={q} ell={ell} d={d} p={p} f={f.f} beta={f.beta} "
                        f"dim={dim} adjoint_pairs={p**dim}"
                    )
                    count += 1
    print(f"PASS {count} adjoint spaces solved from the multiplication tensors")


if __name__ == "__main__":
    main()
