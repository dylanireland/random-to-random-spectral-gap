#!/usr/bin/env python3
"""Checks the theorem and the lemmas of the paper

    The sharp spectral gap of random-to-random shuffling on linear extensions

on small posets. Python 3, no other packages, only whole numbers in every test. The numbers of lemmas and sections are
those of the paper.
Run it with  python3 verify.py . The last line is CONFIRMED, or the program stops with an error.

The rules. P is a set of n elements, some of which have to come before others. A word is a list of all
elements in an allowed order. One step of the shuffle picks two positions i and j at random (each of the n*n
pairs with the same probability), takes the letter at position i and moves it step by step to position j. In every
step it is exchanged with its neighbor. If the two are not allowed to change places, they stay, and the walk goes
on with the neighbor instead.
M is the matrix of this process: M[x][y] is the probability to get from the word x to the word y.

The claim. The largest eigenvalue of M is 1. All others are at most (n+1)(n-2)/n^2, and this number is an eigenvalue
exactly when P falls into two or more parts with no relation between them. With r parts it has multiplicity r-1.

How it is tested. Let B = (n+1)(n-2) I - n^2 M + (n+3) J, where J has all entries 1. J is 0 on the functions with
mean 0, and constants are eigenfunctions of B with a positive eigenvalue. So the claim says: B has no negative
eigenvalue, and 0 is an eigenvalue of B with multiplicity r-1. B has whole entries, and elimination
without rounding (function signature) finds the number of positive, zero and negative eigenvalues.
"""
import itertools
import time

NUMBER_OF_POSETS = {1: 1, 2: 2, 3: 5, 4: 16, 5: 63, 6: 318}   # known numbers, to test the list of posets
MAX_WORDS_6 = 60     # posets with 6 elements are tested if they have at most so many words
MAX_WORDS_J = 60     # Proposition 4.1 is tested on posets with at most so many words


# ------------------------------------------------------------------ posets and words
# A poset with the elements 0, ..., n-1 is a tuple: below[c] is the set of all elements smaller than c.

def canonical(below):
    """The same tuple for two posets exactly if they differ only by the names of the elements."""
    n = len(below)
    above = [sum(c in below[d] for d in range(n)) for c in range(n)]
    kind = [(len(below[c]), above[c]) for c in range(n)]
    groups = [[c for c in range(n) if kind[c] == t] for t in sorted(set(kind))]
    best = None
    for parts in itertools.product(*(itertools.permutations(g) for g in groups)):
        order = [c for part in parts for c in part]
        code = tuple(sum(1 << i for i in range(n) if order[i] in below[c]) for c in order)
        if best is None or code < best:
            best = code
    return tuple(sorted(kind)), best


def all_posets(n):
    """One poset for each isomorphism class. Every poset arises from a smaller one by a new maximal element."""
    if n == 1:
        return [(frozenset(),)]
    found = {}
    for old in all_posets(n - 1):
        for bits in range(1 << (n - 1)):
            down = frozenset(c for c in range(n - 1) if bits >> c & 1)
            if all(old[c] <= down for c in down):
                new = old + (down,)
                found.setdefault(canonical(new), new)
    return list(found.values())


def words(below):
    out = []

    def go(word, left):
        if not left:
            out.append(word)
        for c in sorted(left):
            if not below[c] & left:
                go(word + (c,), left - {c})
    go((), frozenset(range(len(below))))
    return out


def number_of_words(below, elements):
    if not elements:
        return 1
    return sum(number_of_words(below, elements - {c}) for c in elements if not below[c] & elements)


def tau(below, x, k):
    """Exchange the letters at the positions k and k+1 (counted from 1) if this is allowed."""
    a, b = x[k - 1], x[k]
    return x if a in below[b] else x[:k - 1] + (b, a) + x[k + 1:]


def move(below, x, i, j):
    """The move T_ij of the shuffle."""
    for k in (range(i, j) if i <= j else range(i - 1, j - 1, -1)):
        x = tau(below, x, k)
    return x


def components(below):
    n = len(below)
    part = list(range(n))
    for c in range(n):
        for d in below[c]:
            part = [part[c] if q == part[d] else q for q in part]
    return part


# ------------------------------------------------------------------ exact linear algebra

def signature(A):
    """(positive, zero): the numbers of positive and zero eigenvalues of the symmetric matrix A with whole entries.
    Stops with an error if there is a negative one. Symmetric elimination without fractions: before every step
    the entries are minors of A, so the divisions leave no remainder."""
    A = [list(row) for row in A]
    assert all(A[i][j] == A[j][i] for i in range(len(A)) for j in range(i))
    positive, old = 0, 1
    while A:
        p = max(range(len(A)), key=lambda i: A[i][i])
        if A[p][p] <= 0:
            assert not any(any(row) for row in A), 'a negative eigenvalue'
            return positive, len(A)
        A[p], A[-1] = A[-1], A[p]
        for row in A:
            row[p], row[-1] = row[-1], row[p]
        pivot_row = A.pop()
        d = pivot_row.pop()
        for row in A:
            c = row.pop()
            row[:] = [(d * u - c * v) // old for u, v in zip(row, pivot_row)]
        positive, old = positive + 1, d
    return positive, 0


def dot(f, g):
    return sum(u * v for u, v in zip(f, g) if u and v)


# ------------------------------------------------------------------ the tests

def matrix(below, L):
    """n^2 M from the definition."""
    n, number = len(below), {x: i for i, x in enumerate(L)}
    A = [[0] * len(L) for _ in L]
    for x in L:
        for i in range(1, n + 1):
            for j in range(1, n + 1):
                A[number[x]][number[move(below, x, i, j)]] += 1
    return A


def test_theorem(below, L, A):
    n, N, r = len(below), len(L), len(set(components(below)))
    assert all(sum(row) == n * n for row in A)
    B = [[((n + 1) * (n - 2) if i == j else 0) - A[i][j] + n + 3 for j in range(N)] for i in range(N)]
    assert signature(B) == (N - (r - 1), r - 1), 'the theorem fails'
    # the eigenfunctions of Section 7: n^2 M g = (n+1)(n-2) g for g(x) = sum of i c(x_i)
    part = components(below)
    names = sorted(set(part))
    for q in names[1:]:
        c = [part.count(q) if part[e] == names[0] else -part.count(names[0]) if part[e] == q else 0 for e in range(n)]
        g = [sum((i + 1) * c[x[i]] for i in range(n)) for x in L]
        assert any(g) and all(dot(row, g) == (n + 1) * (n - 2) * u for row, u in zip(A, g)), 'eigenfunction'


def test_first_letter_count(below):
    """Lemma 3.1: (n-1) e(P) e(P-i-j) >= n e(P-i) e(P-j) for minimal elements i, j."""
    n, everything = len(below), frozenset(range(len(below)))
    e = {S: number_of_words(below, everything - S) for size in range(3)
         for S in map(frozenset, itertools.combinations(everything, size)) if all(not below[c] for c in S)}
    pairs = 0
    for i, j in itertools.combinations([c for c in range(n) if not below[c]], 2):
        assert (n - 1) * e[frozenset()] * e[frozenset((i, j))] >= n * e[frozenset((i,))] * e[frozenset((j,))]
        pairs += 1
    return pairs


def basis_D(L, k):
    """A basis of D_k: functions of the first k letters whose mean over the k-th letter is 0."""
    count, continuations = {}, {}
    for x in L:
        count[x[:k]] = count.get(x[:k], 0) + 1
    for u in count:
        continuations.setdefault(u[:-1], []).append(u)
    out = []
    for us in continuations.values():
        for u in us[1:]:
            out.append([count[u] if x[:k] == us[0] else -count[us[0]] if x[:k] == u else 0 for x in L])
    return out


def basis_from(L, k):
    """A basis of D_k + ... + D_{n-1}: functions whose mean, given the first k-1 letters, is 0."""
    out, first = [], {}
    for i, x in enumerate(L):
        u = x[:k - 1]
        if u in first:
            out.append([1 if q == i else -1 if q == first[u] else 0 for q in range(len(L))])
        else:
            first[u] = i
    return out


def test_first_letter(L, act, n):
    """Lemma 3.2: R_k <= -1/(n-k) on D_k, tested as a form for all functions in D_k at once."""
    for k in range(1, n):
        D = basis_D(L, k)
        moved = [act[k](V) for V in D]
        signature([[-dot(V, W) - (n - k) * dot(V, tW) for W, tW in zip(D, moved)] for V in D])


def test_three_letters(below, L, n):
    """Lemma 3.3: the difference of the two sides is the sum of squares given there."""
    for k in range(1, n - 1):
        form = {}

        def add(u, v, c):
            for key in ((u, v), (v, u)):
                form[key] = form.get(key, 0) + c
        for x in L:
            y = tau(below, x, k)
            z = tau(below, tau(below, x, k + 1), k)
            add(y[:k], z[:k], 2)
            add(x[:k], y[:k], -2)
            if y != x and x[k - 1] in below[x[k + 1]] and x[k] in below[x[k + 1]]:
                add(x[:k], x[:k], -1)
                add(y[:k], y[:k], -1)
                add(x[:k], y[:k], 2)
        assert not any(form.values()), 'three letters'


def test_proposition(L, act, n):
    """Proposition 4.1 for every k: the form Delta_k(g, V), multiplied by m, has no negative eigenvalue."""
    for k in range(1, n):
        m = n - k + 1
        G, D = basis_from(L, k), basis_D(L, k)
        W = []
        for g in G:
            w = g
            for q in range(n - 1, k - 1, -1):
                w = [u + v for u, v in zip(g, act[q](w))]      # A_q g = g + tau_q A_{q+1} g
            W.append(w)
        moved = [act[k](V) for V in D]
        gg = [[m * (m + 1) * (m - 2) * dot(g, h) - m * dot(v, w) for h, w in zip(G, W)] for g, v in zip(G, W)]
        gV = [[-(m + 1) * dot(w, V) for V in D] for w in W]
        VV = [[-m * dot(V, U) - m * (n - k) * dot(V, tU) for U, tU in zip(D, moved)] for V in D]
        signature([a + b for a, b in zip(gg, gV)] + [list(b) + c for b, c in zip(zip(*gV), VV)] if D else gg)


def second_eigenvalue(A, n):
    """Only for the printed list: the second largest eigenvalue of M, in floating point (power iteration)."""
    N = len(A)
    g = [((7 * i * i + 3 * i + 1) % 101) / 101 for i in range(N)]
    value = 0.0
    for _ in range(3000):
        mean = sum(g) / N
        g = [u - mean for u in g]
        size = max(map(abs, g))
        if size < 1e-200:
            return 0.0
        g = [u / size for u in g]
        h = [sum(a * u for a, u in zip(row, g)) / (n * n) for row in A]
        value = dot(g, h) / dot(g, g)
        g = h
    return value


def describe(below):
    return ' '.join('%d<%d' % (a, b) for b in range(len(below)) for a in sorted(below[b])) or 'no relations'


def main():
    start = time.time()
    print('Second largest eigenvalue for the small posets (rounded, only to look at)')
    for n in range(2, 7):
        P = all_posets(n)
        assert len(P) == NUMBER_OF_POSETS[n]
        tested = disconnected = proposition = pairs = largest = 0
        for below in P:
            pairs += test_first_letter_count(below)
            size = number_of_words(below, frozenset(range(n)))
            if size == 1 or (n == 6 and size > MAX_WORDS_6):
                continue
            L = words(below)
            assert len(L) == size
            A = matrix(below, L)
            test_theorem(below, L, A)
            number = {x: i for i, x in enumerate(L)}
            act = {}
            for k in range(1, n):
                image = [number[tau(below, x, k)] for x in L]
                act[k] = lambda f, image=image: [f[i] for i in image]
            test_first_letter(L, act, n)
            test_three_letters(below, L, n)
            if size <= MAX_WORDS_J:
                test_proposition(L, act, n)
                proposition += 1
            tested, largest = tested + 1, max(largest, size)
            r = len(set(components(below)))
            disconnected += r > 1
            if n <= 4:
                print('  n=%d  bound %.4f  eigenvalue %.4f  %-12s  %2d words  %s' % (
                    n, (n + 1) * (n - 2) / n ** 2, second_eigenvalue(A, n), 'connected' if r == 1 else '%d parts' % r,
                    size, describe(below)))
        print('n=%d: %d posets, one of them the chain. Theorem, Lemmas 3.2 and 3.3 exact on %d of the others (%d of them '
              'disconnected, at most %d words). Lemma 3.1 on all (%d pairs). Proposition 4.1 on %d.'
              % (n, len(P), tested, disconnected, largest, pairs, proposition), flush=True)
    print('%.0f seconds' % (time.time() - start))
    print('CONFIRMED')


if __name__ == '__main__':
    main()
