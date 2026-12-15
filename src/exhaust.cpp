// Exhaust the isotopism identity on F_{3^8} x F_{3^8}, independently of
// the Python arithmetic. No files, parameters or precomputed field tables.
#ifdef NDEBUG
#error "Keep assertions enabled for certificate checks."
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using std::array;
using std::cout;

constexpr int q = 3, n = 6561, Q = 81;
using Matrix = array<int, 8>;
using Map = array<int, n>;
constexpr Matrix M{6485, 3289, 4252, 1005, 493, 5034, 4739, 3867};
constexpr Matrix N{5200, 5102, 2293, 780, 4571, 655, 4843, 712};
constexpr Matrix L{4810, 2524, 6249, 5732, 5423, 1347, 4959, 6219};
int adds[Q][Q], lg[n], powers[2 * n];
inline int add(int a, int b) { return Q * adds[a / Q][b / Q] + adds[a % Q][b % Q]; }
inline int mult(int a, int b) { return a && b ? powers[lg[a] + lg[b]] : 0; }
inline int powr(int x, int j) { return x ? powers[(lg[x] * j) % (n - 1)] : 0; }
void tables() {
    for (int i = 0; i < Q; i++)
        for (int j = 0; j < Q; j++) {
            for (int t = 1; t < Q; t *= 3)
                adds[i][j] += t * ((i / t + j / t) % 3);
        }
    std::fill_n(lg, n, -1);
    int a = 1;
    for (int i = 0; i < n - 1; i++) {
        assert(a > 0 && a < n && lg[a] == -1);
        lg[a] = i;
        powers[i] = powers[i + n - 1] = a;
        int top = a / (n / q);
        a = a * q % n;
        // t^8 + t^3 + 2 = 0 gives t^8 = 1 + 2 t^3.
        for (int j = 0; j < top; j++)
            a = add(a, 55);
    }
    assert(a == 1 && lg[3] == 1 && lg[3774] == 41);
}
Map linear(const Matrix &cols) {
    Map perm{};
    array<bool, n> seen{};
    for (int x = 0; x < n; x++) {
        int y = 0, t = x;
        for (auto b : cols) {
            for (int j = 0; j < t % 3; j++)
                y = add(y, b);
            t /= 3;
        }
        assert(!seen[y]);
        seen[y] = true;
        perm[x] = y;
    }
    return perm;
}
Map conj{}, F{}, G{}, trace_omega{};
inline int product(int x, int y, const Map &sigma) {
    int t = add(mult(conj[x], y), mult(conj[y], x));
    return add(t, trace_omega[add(mult(x, sigma[y]), mult(y, sigma[x]))]);
}
int main() {
    tables();
    for (int i = 0; i < n; i++) {
        conj[i] = powr(i, Q);
        F[i] = powr(i, 3);
        G[i] = powr(i, 27);
        int z = mult(3, i);
        trace_omega[i] = mult(3774, add(z, powr(z, Q)));
    }
    assert(add(3774, conj[3774]) == 0);
    const Map m = linear(M), r = linear(N), l = linear(L);
    cout << "Three invertible linear maps. Checked all 6561 images per map.\n";
    std::uint64_t count = 0;
    for (int x = 0; x < n; x++) {
        int u = m[x];
        for (int y = 0; y < n; y++) {
            int e = product(x, y, F);
            int f = product(u, r[y], G);
            if (l[e] != f || ((e == 0) != (x == 0 || y == 0))) {
                cout << "Failure at " << x << " " << y << "\n";
                return EXIT_FAILURE;
            }
            count++;
        }
    }
    cout << "All " << count << " products agree. No nonzero zero divisors.\n";
}
