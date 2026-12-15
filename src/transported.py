#!/usr/bin/env python3
"""Transport the example to an independently constructed tower and check there."""

from itertools import product
from normalized import Extension


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    f = Extension(3, 4)
    mul, plus, bar = f.times, f.plus, f.bar
    zero, one, two = (0, 0), (1, 0), (2, 0)

    def power(x, n):
        z = one
        while n:
            if n & 1:
                z = mul(z, x)
            n //= 2
            if n:
                x = mul(x, x)
        return z

    theta = next(
        x
        for x in product(range(f.Q), repeat=2)
        if plus(plus(power(x, 8), power(x, 3)), two) == zero
    )
    assert power(theta, 6560) == one
    assert all(power(theta, 6560 // r) != one for r in (2, 5, 41))
    basis = [power(theta, i) for i in range(8)]
    assert f.rank(basis) == 8

    def apply(cols, code):
        result = zero
        for col in cols:
            code, t = divmod(code, 3)
            result = plus(result, f.scale(t, col))
        assert code == 0
        return result

    lift = [apply(basis, i) for i in range(6561)]
    inv = {v: i for i, v in enumerate(lift)}
    assert len(inv) == 6561
    f.beta, f.w = theta, lift[3774]
    assert power(theta, 41) == f.w
    assert bar(f.w) == f.scale(2, f.w)
    cols = [
        [6485, 3289, 4252, 1005, 493, 5034, 4739, 3867],
        [5200, 5102, 2293, 780, 4571, 655, 4843, 712],
        [4810, 2524, 6249, 5732, 5423, 1347, 4959, 6219],
    ]

    def linear(row):
        images = [lift[j] for j in row]
        assert f.rank(images) == 8
        return lambda x: apply(images, inv[x])

    M, N, L = map(linear, cols)
    phi, psi = f.frobenius(3), f.frobenius(27)
    xi = lift[1251]
    assert power(xi, 242) == power(f.beta, 6560 - 80) and power(xi, 82) == two
    R = lambda x: plus(mul(two, x), mul(xi, bar(x)))
    assert all(M(R(x)) == N(x) for x in basis)
    for x, y in product(basis, repeat=2):
        assert L(f.bh(x, y, phi)) == f.bh(M(x), N(y), psi)
        assert L(f.bh(R(x), y, phi)) == f.bh(N(x), N(y), psi)
    test = f.bh(one, theta, phi)
    assert inv[test] == 921 and inv[L(test)] == 259
    w, h, u = (lift[j] for j in (2210, 2635, 10))
    gamma = power(f.beta, 243)
    n = mul(w, bar(w))
    t = mul(h, plus(one, f.scale(2, n)))
    assert power(w, 244) == power(gamma, 6560 - 80) and n != one
    assert phi(h) == f.scale(2, h) and bar(h) == h
    s1 = mul(t, mul(u, bar(u)))
    s2 = mul(mul(t, gamma), mul(mul(phi(w), power(u, 4)), power(f.beta, 6559)))
    assert (inv[s1], inv[s2]) == (4810, 4182)
    for x in basis:
        z = mul(u, x)
        r = mul(bar(w), bar(z))
        assert M(x) == plus(z, r)
        assert N(x) == mul(h, plus(z, f.scale(2, r)))
        a = f.scale(2, plus(x, bar(x)))
        b = mul(power(f.scale(2, f.w), 6559), plus(x, f.scale(2, bar(x))))
        assert L(x) == plus(mul(s1, a), mul(f.w, psi(mul(s2, b))))
    print("Tower K=F_3[T]/(T^4+T+2), F=K[w]/(w^2-T), theta =", theta)
    print(
        "PASS all 6561 encodings, order and ranks, coefficients, both 64-pair identities, original map data."
    )


if __name__ == "__main__":
    main()
