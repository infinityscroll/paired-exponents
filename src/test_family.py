"""Exercise the construction and the projective rank calculation."""

from itertools import product
from math import gcd
from pair import Pair
from certificate import M, N, L


def congruences():
    n = 0
    for q in range(3, 80, 2):
        for ell in range(2, 32, 2):
            Q = q**ell
            for d in range(1, ell, 2):
                if gcd(d, ell) != 1:
                    continue
                assert gcd(q ** (ell + d) + 1, Q**2 - 1) == q + 1
                assert gcd(q**d + 1, Q + 1) == 2
                assert (Q - 1) % (2 * (q + 1)) == 0
                n += 1
    print("Integer gcd checks", n)


def pairs():
    # Reference witness at the displayed integer encodings.
    t = Pair(3, 1, 4, 1, 1, 29, (700, 4920, 2756))
    assert t.verify() == [M, N, L]
    assert (t.w, t.h, t.u, t.s1, t.s2) == (2210, 2635, 10, 4810, 4182)
    print("Regenerated the three matrices in the certificate.")
    print("q ell d beta_log modulus basis_pairs")
    count = total = 0
    for p, e, ell, beta in (
        (3, 1, 2, 1),
        (3, 1, 4, 3),
        (3, 1, 6, 1),
        (3, 1, 8, 7),
        (3, 2, 4, 1),
        (5, 1, 4, 3),
        (5, 1, 6, 5),
        (7, 1, 4, 1),
        (11, 1, 4, 7),
        (13, 1, 4, 1),
        (3, 1, 10, 1),
        (7, 1, 6, 5),
    ):
        mod = None
        for d in range(1, ell):
            if gcd(ell, d) != 1:
                continue
            t = Pair(p, e, ell, d, beta, mod)
            mod = t.F.modulus
            cols = t.verify()
            assert len(cols) == 3
            print(t.q, ell, d, beta, mod, t.F.n**2, flush=True)
            count += 1
            total += t.F.n**2
    print("General instances", count, "basis pairs", total)


def rank(a, p):
    a = [list(row) for row in a]
    k = 0
    for j in range(len(a[0])):
        h = next((r for r in range(k, len(a)) if a[r][j] % p), None)
        if h is None:
            continue
        a[k], a[h] = a[h], a[k]
        for i in range(k + 1, len(a)):
            c = a[i][j] * pow(a[k][j], -1, p) % p
            if c:
                a[i] = [(x - c * y) % p for x, y in zip(a[i], a[k])]
        k += 1
        if k > 2:
            break
    return k


def geometry():
    # Reduced split model over F_3. Full support and both wrap-around
    # patterns are tested. This check concerns the rank lemma alone.
    r = 4
    p = 3
    for d in (1, 3):
        total = 0
        for v in product(range(p), repeat=2 * r):
            a = v[:r]
            b = v[r:]
            m = [[0] * (2 * r) for _ in range(2 * r)]
            for i in range(r):
                m[2 * i][2 * i + 1] = m[2 * i + 1][2 * i] = a[i]
                j = (i + d) % r
                for k in (0, 1):
                    x = 2 * i + k
                    y = 2 * j + (k ^ int(i + d >= r))
                    m[x][y] = m[y][x] = b[i] * (k + 1)
            edges = [i for i, c in enumerate(b) if c]
            ok = False
            if not edges:
                ok = sum(x != 0 for x in a) == 1
            if len(edges) == 1:
                i = edges[0]
                j = (i + d) % r
                ok = (
                    not any(a[t] for t in range(r) if t not in (i, j))
                    and (a[i] * a[j] - 2 * b[i] ** 2) % p == 0
                )
            assert (rank(m, p) == 2) == ok
            total += int(ok)
        assert total == r * p * (p - 1)
        print("Rank check d", d, "matrices", p ** (2 * r), "rank two", total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    congruences()
    geometry()
    pairs()
