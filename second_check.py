#!/usr/bin/env python3
"""Second check of the paper

    The sharp spectral gap of random-to-random shuffling on linear extensions

It shares no code with verify.py and uses other methods. Python 3, no other packages, exact numbers in every test.
Run it with  python3 second_check.py . The last line is CONFIRMED, or the program stops with an error.
The numbers of lemmas and sections are those of the paper.

Part 1, the theorem. All eigenvalues of the matrix n^2 M are real and lie between -n^2 and n^2. So no coefficient of its
characteristic polynomial is larger than (1+n^2)^N in absolute value, where N is the number of words, and the
polynomial can be computed modulo the prime number 2^607 - 1. For a polynomial that has only real roots Descartes' rule is
exact: the number of sign changes of the coefficients is the number of positive roots. With x = (n+1)(n-2) + t it
tells how many eigenvalues are above the bound of the theorem (one, namely n^2), and the number of vanishing last
coefficients tells how many are equal to the bound (r-1 for a poset with r components).
Part 2, the induction step. Lemma 3.4 and the identity of Lemma 4.2, for random functions on the words of small posets.
Part 3, the algebra of Section 5 at many rational points: the squares in both cases, the coefficients A, B, W and the
determinant.
Part 4, the last step of Section 6: the equations (6.1) alone force the function on the minimal elements to be constant
on every component.
"""
import itertools
import random
import time
from fractions import Fraction

PRIME = 2 ** 607 - 1
NUMBER_OF_ORDERS = {2: 2, 3: 7, 4: 40, 5: 357, 6: 4824}


# ------------------------------------------------------------------ posets, words, moves
# An order is a poset on 0, ..., n-1 in which a below b implies a < b as numbers, given as the set of its pairs (a, b). Up to the
# names of the elements the list of all orders contains every poset, some of them several times.

def orders(n):
    pairs = list(itertools.combinations(range(n), 2))
    found = 0
    for chosen in itertools.product((False, True), repeat=len(pairs)):
        less = {q for q, c in zip(pairs, chosen) if c}
        if all((a, d) in less for a, b in less for c, d in less if b == c):
            found += 1
            yield less
    assert found == NUMBER_OF_ORDERS[n]


def without_names(n, less):
    """The same for two orders exactly if they differ only by the names of the elements."""
    return min(sorted((p[a], p[b]) for a, b in less) for p in itertools.permutations(range(n)))


def linear_extensions(n, less, most=10 ** 9):
    """All words, or None if there are more than most."""
    out = [()]
    for _ in range(n):
        out = [w + (c,) for w in out for c in range(n)
               if c not in w and all(a in w for a, b in less if b == c)]
        if len(out) > most:
            return None
    return out


def walk(less, word, i, j):
    """The letter at position i walks to position j (counted from 1). Where it is blocked, its neighbor walks on."""
    w = list(word)
    step = 1 if i < j else -1
    while i != j:
        u, v = w[i - 1], w[i - 1 + step]
        if (u, v) not in less and (v, u) not in less:
            w[i - 1], w[i - 1 + step] = v, u
        i += step
    return tuple(w)


def component_of(n, less):
    part = list(range(n))
    while True:
        new = [min([part[c]] + [part[a] for a, b in less if b == c] + [part[b] for a, b in less if a == c])
               for c in range(n)]
        if new == part:
            return part
        part = new


# ------------------------------------------------------------------ part 1

def characteristic_polynomial(matrix):
    """The coefficients of det(x - matrix), the constant one first. Computed modulo PRIME: first the matrix is brought to a
    form with zeros below the first subdiagonal by similarity, then comes the usual recursion for the leading blocks."""
    H = [[v % PRIME for v in row] for row in matrix]
    N = len(H)
    for j in range(N - 2):
        p = next((i for i in range(j + 1, N) if H[i][j]), None)
        if p is None:
            continue
        H[p], H[j + 1] = H[j + 1], H[p]
        for row in H:
            row[p], row[j + 1] = row[j + 1], row[p]
        inverse = pow(H[j + 1][j], -1, PRIME)
        for i in range(j + 2, N):
            if H[i][j]:
                f = H[i][j] * inverse % PRIME
                H[i] = [(u - f * v) % PRIME for u, v in zip(H[i], H[j + 1])]
                for row in H:
                    row[j + 1] = (row[j + 1] + f * row[i]) % PRIME
    block = [[1]]
    for k in range(N):
        new = [0] + block[k]
        for d, c in enumerate(block[k]):
            new[d] -= H[k][k] * c
        f = 1
        for i in range(k - 1, -1, -1):
            f = f * H[i + 1][i] % PRIME
            for d, c in enumerate(block[i]):
                new[d] -= f * H[i][k] * c
        block.append([v % PRIME for v in new])
    return [v if 2 * v < PRIME else v - PRIME for v in block[N]]


def shift(c, s):
    """The coefficients of c(s + t) as a polynomial in t."""
    c = list(c)
    for i in range(len(c) - 1):
        for j in range(len(c) - 2, i - 1, -1):
            c[j] += s * c[j + 1]
    return c


def sign_changes(c):
    c = [v for v in c if v]
    return sum((u < 0) != (v < 0) for u, v in zip(c, c[1:]))


def part_1():
    for n in (2, 3, 4, 5):
        done = disconnected = 0
        for less in orders(n):
            L = linear_extensions(n, less)
            N = len(L)
            if N == 1:
                continue
            number = {x: i for i, x in enumerate(L)}
            A = [[0] * N for _ in L]
            for x in L:
                for i in range(1, n + 1):
                    for j in range(1, n + 1):
                        A[number[x]][number[walk(less, x, i, j)]] += 1
            # Lemma 2.1: n^2 M is the product of the transpose of A_1 with A_1
            B = [[0] * N for _ in L]
            for x in L:
                moved = [number[walk(less, x, 1, j)] for j in range(1, n + 1)]
                for y in moved:
                    for z in moved:
                        B[y][z] += 1
            assert A == B, 'Lemma 2.1'
            assert 2 * (1 + n * n) ** N < PRIME
            c = characteristic_polynomial(A)
            assert c[N] == 1 and -c[N - 1] == sum(A[i][i] for i in range(N))
            above = shift(c, (n + 1) * (n - 2))
            equal = next(i for i, v in enumerate(above) if v)
            r = len(set(component_of(n, less)))
            assert sign_changes(above) == 1 and shift(c, n * n)[0] == 0, 'an eigenvalue above the bound'
            assert equal == r - 1, 'multiplicity'
            assert sign_changes([v if i % 2 else -v for i, v in enumerate(c)]) == 0, 'a negative eigenvalue'
            done += 1
            disconnected += r > 1
        print('Part 1, n=%d: Lemma 2.1 and the theorem on all %d orders that are not chains (%d disconnected)' % (n, done, disconnected),
              flush=True)


# ------------------------------------------------------------------ part 2

class Functions:
    """Functions on the words of a poset, as lists of numbers, and the operators of Sections 2 to 4."""

    def __init__(self, n, less, L):
        self.n, self.L = n, L
        number = {x: i for i, x in enumerate(L)}
        self.image = {k: [number[walk(less, x, k, k + 1)] for x in L] for k in range(1, n)}

    def inner(self, f, g):
        return sum((u * v for u, v in zip(f, g)), Fraction(0)) / len(self.L)

    def tau(self, k, f):
        return [f[i] for i in self.image[k]]

    def Q(self, k, f):
        total, count = {}, {}
        for x, v in zip(self.L, f):
            total[x[:k]] = total.get(x[:k], 0) + v
            count[x[:k]] = count.get(x[:k], 0) + 1
        return [Fraction(total[x[:k]]) / count[x[:k]] for x in self.L]

    def part(self, k, f):
        return combine((1, self.Q(k, f)), (-1, self.Q(k - 1, f)))

    def R(self, k, a):
        return self.part(k, self.tau(k, a))

    def S(self, k, a):
        return self.part(k + 1, self.tau(k, a))

    def Y(self, k, a):
        return combine((-1, a), (k - self.n, self.R(k, a)))

    def beta(self, k, a):
        t = self.tau(k, a)
        return self.inner(t, self.tau(k + 1, t)) - self.inner(a, t)

    def w(self, k, g):
        """A_k applied to g - Q_{k-1} g, from the sum that defines A_k."""
        f = combine((1, g), (-1, self.Q(k - 1, g)))
        out = f
        for j in range(k, self.n):
            h = f
            for q in range(j, k - 1, -1):
                h = self.tau(q, h)
            out = combine((1, out), (1, h))
        return out

    def delta(self, k, g, V):
        m = self.n - k + 1
        f, w = combine((1, g), (-1, self.Q(k - 1, g))), self.w(k, g)
        return ((m + 1) * (m - 2) * self.inner(f, f) - self.inner(w, w)
                - Fraction(2 * (m + 1), m) * self.inner(w, V) + self.inner(V, self.Y(k, V)))

    def H(self, k, a, b, w, V, C):
        inner, m = self.inner, self.n - k + 1
        p, kappa = m - 1, Fraction(m + 1, m)
        Sa, Ya = self.S(k, a), self.Y(k, a)
        YC = self.Y(k, combine((1, C), (-1, self.R(k, C))))
        return ((m - 2) * inner(a, a) + 2 * inner(a, Ya) + m * inner(b, b) + inner(w, w) / m
                - 2 * p * inner(Sa, b) - 2 * inner(Sa, w) - 2 * inner(self.tau(k, w), b)
                + Fraction(2 * (m + 1), p) * inner(w, self.S(k, C)) - kappa * inner(C, YC)
                + 2 * kappa * inner(Ya, V) - 2 * kappa * inner(w, self.S(k, V)) + inner(V, self.Y(k, V)))


def combine(*terms):
    out = [0] * len(terms[0][1])
    for c, f in terms:
        out = [u + c * v for u, v in zip(out, f)]
    return out


def part_2():
    rng = random.Random(2014)
    for n in (3, 4, 5, 6):
        done, steps, posets = 0, 0, set()
        for number, less in enumerate(orders(n)):
            if n == 6 and number % 12:
                continue
            L = linear_extensions(n, less, 60)
            if L is None or len(L) == 1:
                continue
            X = Functions(n, less, L)

            def anything():
                return [rng.randint(-9, 9) for _ in L]
            g = anything()
            assert not any(X.w(n - 1, g)) and X.delta(n - 1, g, X.part(n - 1, anything())) == 0, 'the start'
            for k in range(1, n - 1):
                m = n - k + 1
                kappa = Fraction(m + 1, m)
                V, C = X.part(k, anything()), X.part(k, anything())
                SC = X.S(k, C)
                assert combine((1, X.R(k, C)), (1, SC)) == X.tau(k, C), 'Lemma 2.2'
                quadratic = X.inner(C, X.Y(k, combine((1, C), (-1, X.R(k, C)))))
                assert X.inner(SC, X.Y(k + 1, SC)) == quadratic - (m - 2) * X.beta(k, C), 'Lemma 3.4'
                a, b, w_next = X.part(k, g), X.part(k + 1, g), X.w(k + 1, g)
                rest = Fraction(0)
                for i in range(k + 2, n):
                    f = combine((m, X.part(i, g)), (-1, X.tau(k, X.part(i, w_next))))
                    rest += X.inner(f, f)
                right = (kappa * X.delta(k + 1, g, SC) + X.H(k, a, b, X.part(k + 1, w_next), V, C)
                         + rest / m + kappa * (m - 2) * X.beta(k, C))
                assert X.delta(k, g, V) == right, 'Lemma 4.2'
                steps += 1
            done += 1
            posets.add(tuple(without_names(n, less)))
        print('Part 2, n=%d: Lemmas 3.4 and 4.2 with random functions on %d orders (%d different posets), %d steps'
              % (n, done, len(posets), steps), flush=True)


# ------------------------------------------------------------------ part 3

def h(m, y, a, b, w, V, C):
    """The form h of Section 5 for b = s*b' and w = s*w', where b', w' are the arguments. Then only s^2 occurs. It is the form H of
    Lemma 4.2 with the numbers rho for R, s for S, -rho for R', and y for Y."""
    p, kappa = m - 1, Fraction(m + 1, m)
    rho = -(1 + y) / p
    ss = 1 - rho * rho
    return ((m - 2 + 2 * y) * a * a + m * ss * b * b + ss * w * w / m
            - 2 * p * ss * a * b - 2 * ss * a * w + 2 * rho * ss * w * b
            + Fraction(2 * (m + 1), p) * ss * w * C - kappa * y * (1 - rho) * C * C
            + 2 * kappa * y * a * V - 2 * kappa * ss * w * V + y * V * V)


def part_3():
    rng = random.Random(1412)
    points = 0

    def number():
        return Fraction(rng.randint(-40, 40), rng.randint(1, 15))
    for m in range(3, 41):
        p, kappa = m - 1, Fraction(m + 1, m)
        assert 3 - kappa ** 2 > 0
        for z in range(1, 40):
            y = Fraction(z * (m - 2), 40)
            ss = (m + y) * (m - 2 - y) / p ** 2
            assert ss == 1 - ((1 + y) / p) ** 2
            A = y * (m * m - 1 + m * y) / m ** 2
            B_s = (m + 1 - m * y) / m ** 2                       # B = s * B_s
            W = (m - 2 - y) * (m * y - (2 * m + 1) + m * (m + 1) / (p * y)) / (p * m) ** 2
            assert A * W - ss * B_s ** 2 == (m + 1) * (m - 2 - y) * y / (p ** 3 * m ** 2), 'determinant'
            assert A > 0 and A * W - ss * B_s ** 2 > 0
            a, b, w, V = number(), number(), number(), number()
            C = m * ss * w / (y * (m + y))
            squares = (y * (V + kappa * (y * a - ss * w) / y) ** 2
                       + m * ss * (b - (p * a + (1 + y) * w / p) / m) ** 2
                       + A * a * a + 2 * ss * B_s * a * w + ss * W * w * w)
            assert h(m, y, a, b, w, V, C) == squares, 'case 0 < y < m-2'
            points += 1
        # y = 0: here p^2 s^2 = m(m-2), and the square (sqrt(m) b - sqrt(m-2) a)^2 is written out
        a, b, w, V = number(), number(), number(), number()
        ss = Fraction(m * (m - 2), p * p)
        C = Fraction(p, m + 1) * (a + b / p + kappa * V)
        assert h(m, Fraction(0), a, b, w, V, C) == ss * w * w / m + m * ss * b * b + (m - 2) * a * a - 2 * p * ss * a * b
        # y = m-2, that is rho = -1 and s = 0
        assert h(m, Fraction(m - 2), a, b, w, V, 0) == (m - 2) * ((V + kappa * a) ** 2 + (3 - kappa ** 2) * a * a)
        points += 2
    print('Part 3: the algebra of Section 5 at %d rational points, m = 3 to 40' % points, flush=True)


# ------------------------------------------------------------------ part 4

def part_4():
    for n in (3, 4, 5, 6):
        done = 0
        for less in orders(n):
            minimal = [c for c in range(n) if all(b != c for a, b in less)]
            joined = {c: c for c in minimal}
            for x in linear_extensions(n, less):
                for k in range(1, n - 1):
                    u, v, c = x[k - 1:k + 2]
                    if (u, v) not in less and (u, c) in less and (v, c) in less:
                        i = walk(less, x, k, 1)[0]
                        j = walk(less, walk(less, x, k, k + 1), k, 1)[0]
                        assert (i == u or (i, u) in less) and (j == v or (j, v) in less)
                        if joined[i] != joined[j]:
                            old, new = joined[i], joined[j]
                            joined = {q: new if t == old else t for q, t in joined.items()}
            part = component_of(n, less)
            assert all((joined[i] == joined[j]) == (part[i] == part[j]) for i in minimal for j in minimal), 'Section 6'
            done += 1
        print('Part 4, n=%d: the last step of Section 6 on all %d orders' % (n, done), flush=True)


if __name__ == '__main__':
    start = time.time()
    part_1()
    part_2()
    part_3()
    part_4()
    print('%.0f seconds' % (time.time() - start))
    print('CONFIRMED')
