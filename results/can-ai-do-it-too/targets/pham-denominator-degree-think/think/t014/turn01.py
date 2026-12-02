import json
from functools import lru_cache
from itertools import product

from sympy import Poly, symbols

x = symbols("x")
X = Poly(x, x, domain="ZZ")
ONE = X**0
ZERO = ONE - ONE


@lru_cache(None)
def word_stats(cap, first_bound):
    """Polynomials for legal words, and for words with a marked last-site visit."""
    last = len(cap) - 1

    @lru_cache(None)
    def visit(left, bound):
        n = sum(left)
        words = [1] + [0] * n
        marked = [0] * (n + 1)
        for h in range(min(last, bound) + 1):
            if not left[h]:
                continue
            rem = left[:h] + (left[h] - 1,) + left[h + 1:]
            a, f = visit(rem, min(last, h + 2))
            for d, (u, v) in enumerate(zip(a, f), 1):
                words[d] += u
                marked[d] += v + (u if h == last else 0)
        return words, marked

    a, f = visit(cap, first_bound)
    visit.cache_clear()
    return tuple(Poly.from_list(v[::-1], x, domain="ZZ") for v in (a, f))


def denominator(pairs):
    """Each triple gives consecutive block types and their cyclic frequency."""
    total_a = total_f = ZERO
    transfers = []
    for left, right, frequency in pairs:
        n = len(left)
        assert len(right) == n and left[-1] == right[-1] == 1
        assert left[0] == right[0] == 0
        assert left[-2] == 1 or right[1] == 0

        # A site h has multiplicity 1-b_h+b_(h+1). Each block ends
        # at a hole (B followed by W). The assertion above ensures at
        # least one neighbor of that hole is single, so no second upward
        # crossing is possible. The entire excursion to its right is
        # inserted just after a marked visit to the last occupied site.
        cap = tuple(1 - u + v for u, v in zip(left, left[1:]))
        transfers.append(word_stats(cap, 0))

        bits = left + right
        for s in range(n):
            # Put b_0 at s. Initial row i has size k|P|-i+b_i,
            # and the initial length is k|P|-1+b_0. Thus h <= 2-b_0.
            # Subsequently the removed size becomes the new length and
            # surviving rows gain one, giving h' <= h+2. At fixed depth
            # the length drops at most one per move, so newly created
            # ones cannot become playable as k tends to infinity.
            end = n - 1 if n - 1 >= s + 2 else 2 * n - 1
            # At h=0 only row i=1 can contribute. Choose the end hole
            # at least two sites from s, so the first move is on its left.
            initial = (bits[s + 1],) + tuple(
                1 - bits[j] + bits[j + 1] for j in range(s + 1, end)
            )
            a, f = word_stats(initial, 2 - bits[s])
            total_a += frequency * a
            total_f += frequency * f

    a, f = transfers[0]
    assert all(t == (a, f) for t in transfers)

    # After crossing, the first site is compulsory. The nonempty
    # right-hand series is G = (a-1) + f*G_next. All blocks have the
    # same transfer and f(0)=0, hence G = (a-1)/(1-f) as a formal series.
    q = ONE - f
    # A reverse path of length d from all cycle roots counts each node
    # of level <= d once: its forward path of length d is unique.
    num = (ONE - X) * (total_a * q + total_f * (a - ONE))
    reduced = q.exquo(q.gcd(num))
    return reduced if reduced.nth(0) > 0 else -reduced


A = (0, 0, 1, 1, 1)
B = (0, 0, 0, 1, 1)


def family(m):
    assert m >= 2
    return denominator([(A, A, m - 2), (A, B, 1), (B, A, 1)])


def least_violating_length():
    assert family(2).degree() < 10
    for n in range(3, 10):
        for w in product((0, 1), repeat=n):
            if any(w[i:] + w[:i] <= w for i in range(1, n)):
                continue  # Strict rotation minimum: primitive, counted once.
            # A primitive word of length >=3 is not alternating. A run
            # of length >=2 supplies a BW hole with a single neighbor.
            j = next(i for i in range(n)
                     if w[i] == 1 and w[(i + 1) % n] == 0
                     and (w[i - 1] == 1 or w[(i + 2) % n] == 0))
            block = w[j + 1:] + w[:j + 1]
            if denominator([(block, block, 1)]).degree() < n:
                return n
    return 10


m = 10**9
q = family(m)
# This also certifies persistence for every m: the unpruned series
# cannot be a polynomial (cycle paths exist at every depth), and the
# final factor 1-x cannot cancel this irreducible denominator.
raw = ONE - word_stats((1, 2, 1, 1), 0)[1]
assert raw.is_irreducible and raw.eval(1) != 0 and q == raw

print(json.dumps({
    "violates": int(q.degree()) < 5 * m,
    "parameters": f"m={m}, |P|={5*m}",
    "value": (f"reduced denominator={q.as_expr()}; degree={q.degree()}; "
              f"smallest violating length={least_violating_length()}"),
    "construction": f"Cyclic word consisting of {m-1} copies of WWBBB followed by WWWBB."
}))
