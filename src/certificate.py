"""Check a concrete isotopism from BH(3,4,1) to BH(3,4,3).

This verifier is self-contained. Integers stand for eight ternary digits,
least significant digit first, in F_3[t]/(t^8+t^3+2).
"""

from itertools import product

M = (6485, 3289, 4252, 1005, 493, 5034, 4739, 3867)
N = (5200, 5102, 2293, 780, 4571, 655, 4843, 712)
L = (4810, 2524, 6249, 5732, 5423, 1347, 4959, 6219)
BASIS = tuple(3**i for i in range(8))
BETA, OMEGA = 3, 3774


def digits(x):
    return [(x // v) % 3 for v in BASIS]


def pack(v):
    return sum((x % 3) * j for x, j in zip(v, BASIS))


def add(x, y):
    return pack(a + b for a, b in zip(digits(x), digits(y)))


def mul(x, y):
    c = [0] * 15
    a, b = digits(x), digits(y)
    for i in range(8):
        for j in range(8):
            c[i + j] += a[i] * b[j]
    for i in range(14, 7, -1):
        c[i - 8] -= 2 * c[i]
        c[i - 5] -= c[i]
    return pack(c)


def power(x, t):
    v = 1
    while t:
        if t % 2:
            v = mul(v, x)
        x = mul(x, x)
        t //= 2
    return v


def linear(cols, x):
    v = digits(x)
    return pack(sum(a * b for a, b in zip(v, row)) for row in zip(*map(digits, cols)))


def bh(x, y, d):
    s = add(mul(power(x, 81), y), mul(x, power(y, 81)))
    u = mul(BETA, add(mul(power(x, 3**d), y), mul(x, power(y, 3**d))))
    return add(s, mul(OMEGA, add(u, power(u, 81))))


def verify():
    # t has order 6560 = 2^5 * 5 * 41. Its powers therefore exhaust
    # every nonzero residue, proving that the quotient is a field.
    assert power(3, 6560) == 1
    assert all(power(3, 6560 // a) != 1 for a in (2, 5, 41))
    assert power(BETA, 3280) == 2 and power(3, 41) == OMEGA
    assert add(OMEGA, power(OMEGA, 81)) == 0
    for cols in (M, N, L):
        assert len({linear(cols, x) for x in range(6561)}) == 6561
    print("Field and coefficients verified. All three maps are bijective.")
    for x, y in product(BASIS, repeat=2):
        z = bh(x, y, 1)
        u = linear(L, z)
        assert u == bh(linear(M, x), linear(N, y), 3), (x, y)
    print("Verified all 64 basis pairs by polynomial arithmetic.")
    # The normalization of Feng and Li, equation (4.2). With a=2 and
    # b=1 choose xi so that R(x)=a*x+b*xi*bar(x) satisfies M R=N.
    xi = 1251
    assert power(xi, 242) == power(BETA, 6560 - 80)
    assert power(xi, 82) == 2 and (2 * 2 - power(xi, 82)) % 3 == 2
    for x in BASIS:
        r = add(mul(2, x), mul(xi, power(x, 81)))
        assert linear(M, r) == linear(N, x)
        for y in BASIS:
            assert linear(L, bh(r, y, 1)) == bh(linear(N, x), linear(N, y), 3)
    print("Equation (4.2) holds with a=2, b=1, xi=1251 and nonsquare determinant 2.")
    print(
        "At (1,3) the first product is",
        bh(1, 3, 1),
        "and the common value is",
        linear(L, bh(1, 3, 1)),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    verify()
