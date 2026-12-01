```python
from time import monotonic

START = monotonic()
deadline = START + 845
import json
from functools import lru_cache
from itertools import combinations


class TimeUp(Exception):
    pass


class Candidate(Exception):
    pass


def tick():
    if monotonic() >= deadline:
        raise TimeUp


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))
binary_done = []
plane_done = []


def P(q, j):
    return (q ** (j + 1) - 1) // (q - 1)


def digit_sum(n, q):
    total = 0
    while n:
        tick()
        n, a = divmod(n, q)
        total += a
    return total


@lru_cache(maxsize=8192)
def A(q, t, D):
    tick()
    if not t or D < 0:
        return 0
    u, v = divmod(t, q)
    # Split off the least significant digit, including the final partial block.
    total = max(0, min(v, D - digit_sum(u, q) + 1))
    for a in range(min(q - 1, D) + 1):
        tick()
        total += A(q, u, D - a)
    return total


@lru_cache(maxsize=256)
def K(q, D, j):
    return sum(A(q, q ** i, D - 1) for i in range(j + 1))


@lru_cache(maxsize=8192)
def h(q, D, n):
    tick()
    if D <= 0 or n == 0:
        return 0
    s, power = 0, 1
    while power * q <= n:
        tick()
        power *= q
        s += 1
    a, b = divmod(n, power)
    if b <= P(q, s - 1):
        return A(q, a * power, D) + h(q, D - q + 1, b)
    return min(A(q, n, D), K(q, D, s) + A(q, n - P(q, s), D - 1))


def prediction(q, m, d):
    k, N = K(q, d, m), P(q, m)
    cap = [0] * (k + 1)
    # Strictly the maximum in the question; do not assume h is monotone.
    for n in range(N + 1):
        tick()
        v = h(q, d, n)
        if v <= k:
            cap[v] = n
    for v in range(1, k + 1):
        tick()
        cap[v] = max(cap[v], cap[v - 1])
    return k, cap


@lru_cache(maxsize=128)
def affine_lower(L, d):
    """Lower bounds on affine binary degree-at-most-d ranks, by set size."""
    tick()
    N = 1 << L
    if d >= L:
        return tuple(range(N + 1))  # Point indicators have degree at most L.
    if d == 0:
        return (0,) + (1,) * N
    top, bottom = affine_lower(L - 1, d), affine_lower(L - 1, d - 1)
    result = []
    for n in range(N + 1):
        tick()
        best = n
        # Project onto rows not using the last variable. The projected columns
        # cover the union of the slices. For every point of their intersection,
        # the difference of its two columns is in the projection kernel and
        # contains its entire degree-(d-1) evaluation column in the lower rows.
        for i in range(max(0, n - N // 2), n // 2 + 1):
            tick()
            best = min(best, top[n - i] + bottom[i])
        result.append(best)
    return tuple(result)


def binary_case(m, d):
    q, N = 2, P(2, m)
    k, cap = prediction(q, m, d)
    lower = affine_lower(m + 1, d)
    ranks = [0]
    for n in range(1, N + 1):
        tick()
        # The nonzero binary vectors are precisely the normalized points.
        # Every nonconstant squarefree monomial of degree <= d homogenizes
        # to degree d by repeating a variable already present. Adjoining the
        # origin and the constant row therefore raises rank by exactly one.
        # On masks 0..n, Boolean monomial evaluation is the subset-incidence
        # matrix: the present degree-eligible masks give a unit triangular
        # minor, and all other rows vanish.
        ranks.append(ranks[-1] + (pop(n) <= d))
        require(ranks[n] == lower[n + 1] - 1,
                "Binary extremal-rank certificates did not meet")
    require(ranks[N] == k, "Binary dimension mismatch")
    for n, rank in enumerate(ranks):
        tick()
        if rank < k and n > cap[rank]:
            raise Candidate(q, m, d, k - rank, N - cap[rank], tuple(range(n)))
    for t in range(k):
        tick()
        if ranks[cap[t]] > t:
            raise Candidate(q, m, d, k - t, N - cap[t], None)
    binary_done.append((m, d))


class Field:
    def __init__(self, q):
        require(q in (2, 5, 7, 8, 9, 11, 13), "Unsupported field")
        self.mul, self.sub = [], []
        for a in range(q):
            tick()
            M, S = [], []
            for b in range(q):
                tick()
                if q == 8:  # Polynomial bits, modulo X^3+X+1.
                    c, u, v = 0, a, b
                    while v:
                        tick()
                        if v & 1:
                            c ^= u
                        u <<= 1
                        if u & 8:
                            u ^= 11
                        v >>= 1
                    s = a ^ b
                elif q == 9:  # a0+3*a1 encodes a0+a1*X, X^2=-1.
                    a1, a0 = divmod(a, 3)
                    b1, b0 = divmod(b, 3)
                    c = (a0*b0 - a1*b1) % 3 + 3*((a0*b1 + a1*b0) % 3)
                    s = (a0 - b0) % 3 + 3*((a1 - b1) % 3)
                else:
                    c, s = a*b % q, (a-b) % q
                M.append(c)
                S.append(s)
            self.mul.append(M)
            self.sub.append(S)
        self.inv = [None] + [self.mul[a].index(1) for a in range(1, q)]
        self.powers = []
        for a in range(q):
            tick()
            row = [1]
            for _ in range(32):  # Maximum exponent searched is 24.
                row.append(self.mul[row[-1]][a])
            self.powers.append(row)


field = lru_cache(maxsize=7)(Field)


def infinity_profile(q, d, C):
    """Largest infinity subset of each exact rank, with an attaining bit mask."""
    F = field(q)
    missing = [i for i in range(d + 1) if not (C >> i) & 1]
    cols = [tuple(int(i == 0) for i in missing)]
    for t in range(q):
        tick()
        cols.append(tuple(F.powers[t][d-i] for i in missing))

    pivots = [None] * len(missing)

    def insert(col):
        v = list(col)
        for j in range(len(v)):
            tick()
            a = v[j]
            if not a:
                continue
            row = pivots[j]
            if row is None:
                scale = F.mul[F.inv[a]]
                pivots[j] = tuple(scale[x] for x in v)
                return j
            mul = F.mul[a]
            for i in range(j, len(v)):
                v[i] = F.sub[v[i]][mul[row[i]]]
        return -1

    full = 0
    for col in cols:
        tick()
        full += insert(col) >= 0
    length = q + 1
    if full == length:
        return [(1 << j) - 1 for j in range(length + 1)]
    pivots[:] = [None] * len(missing)
    best = [-1] * (full + 1)

    def visit(j, rank, mask):
        tick()
        if rank == full or j == length:
            mask |= (1 << length) - (1 << j)
            if best[rank] < 0 or pop(mask) > pop(best[rank]):
                best[rank] = mask
            return
        pivot = insert(cols[j])
        if pivot < 0:
            # Including a dependent column dominates omitting it.
            visit(j + 1, rank, mask | (1 << j))
        else:
            visit(j + 1, rank + 1, mask | (1 << j))
            pivots[pivot] = None
            visit(j + 1, rank, mask)

    visit(0, 0, 0)
    return best


def interval(lo, hi):
    return ((1 << (hi - lo + 1)) - 1) << lo


def cells(q, d, C):
    # T is a coordinate down-set in the integer indexing of the field elements.
    # C specifies exactly the included cells of total degree d. A cell below
    # an included diagonal cell is forced. An above-diagonal cell is possible
    # iff every diagonal predecessor belongs to C. All such high cells can be
    # included simultaneously without forcing any optional low cell.
    for degree in range(2*q - 1):
        tick()
        for x in range(max(0, degree-q+1), min(q-1, degree) + 1):
            tick()
            y = degree - x
            z = q + 1 + q*x + y
            if degree <= d:
                if C & interval(x, d-y):
                    yield z, 0  # Forced, contributes to affine rank.
                elif degree < d:
                    yield z, 1  # Optional, contributes to affine rank.
            elif not (interval(d-y, x) & ~C):
                yield z, 2  # Free of affine rank cost.


def plane_case(q, d):
    k, cap = prediction(q, 2, d)
    N, lo = P(q, 2), d-q+1
    progress = [q, d, 0]
    plane_done.append(progress)
    for pattern in range(1 << (q-lo)):
        tick()
        C = pattern << lo
        counts = [0, 0, 0]
        for _, kind in cells(q, d, C):
            tick()
            counts[kind] += 1
        forced, optional, high = counts

        # In the affine chart use monic Newton products N_i(x)N_j(y),
        # cycling nodes after q factors. On T the indices in T with i+j<=d
        # are triangularly independent; every other product vanishes. These
        # vanishing products span the affine kernel. After homogenization
        # only i+j=d survives at infinity, giving exactly the missing
        # diagonal monomials x^i y^(d-i). Thus the two ranks below ADD.
        for s, mask in enumerate(infinity_profile(q, d, C)):
            tick()
            if mask < 0:
                continue
            for j in range(optional + 1):
                tick()
                rank = forced + j + s
                size = forced + j + high + pop(mask)
                require(rank <= k, "Plane rank exceeds dimension")
                # All optional counts are attained by filling in degree order.
                # B_r is nondecreasing by its definition, so k-rank is the
                # strongest legal r for a vanishing-set witness.
                if rank < k and size > cap[rank]:
                    ids = [i for i in range(q+1) if (mask >> i) & 1]
                    left = j
                    for z, kind in cells(q, d, C):
                        tick()
                        if kind != 1 or left:
                            ids.append(z)
                            left -= kind == 1
                    raise Candidate(q, 2, d, k-rank, N-cap[rank], tuple(ids))
        progress[2] += 1


def search():
    # Order by estimated arithmetic work, not just by q. Skip d<q and the
    # reported complete plane hierarchies. Binary m>=6 and plane q>=11 also
    # go outside the entire reported parameter box.
    jobs = []
    for m in range(3, 9):
        for d in range(2, m+1):
            jobs.append((4 ** (m+1) // 4, 2, m, d))
    for q in (5, 7, 8, 9, 11, 13):
        for d in range(q, 2*q-1):
            width = 2*q-1-d
            cost = (1 << width) * (q*q + (q+1)*(1 << (q+1)))
            jobs.append((cost, q, 2, d))
    for _, q, m, d in sorted(jobs):
        tick()
        if q == 2:
            binary_case(m, d)
        else:
            plane_case(q, d)


# Independent verifier: literal digit counting and h recursion, followed by
# Gaussian elimination of actual homogeneous monomial evaluations.
def literal_prediction(q, m, d, r):
    @lru_cache(maxsize=4096)
    def count(t, D):
        ans = 0
        for i in range(t):
            tick()
            x, total = i, 0
            while x:
                tick()
                total += x % q
                x //= q
            ans += total <= D
        return ans

    def dimension(D, j):
        return sum(count(q**i, D-1) for i in range(j+1))

    def H(D, n):
        tick()
        if n == 0 or D <= 0:
            return 0
        digits = []
        x = n
        while x:
            tick()
            digits.append(x % q)
            x //= q
        s = len(digits)-1
        lead = digits[-1] * q**s
        b = n-lead
        prev = sum(q**i for i in range(s))
        if b <= prev:
            return count(lead, D) + H(D-q+1, b)
        return min(count(n, D), dimension(D, s) + count(n-prev-q**s, D-1))

    N = sum(q**i for i in range(m+1))
    k, largest = dimension(d, m), 0
    for n in range(N+1):
        tick()
        if H(d, n) <= k-r:
            largest = n
    return N, k, N-largest


def point(q, m, index):
    # Increasing chart dimension, then big-endian trailing field digits.
    width = 1
    for free in range(m+1):
        tick()
        if index < width:
            coords = [0] * (m+1)
            coords[m-free] = 1
            for j in range(m, m-free, -1):
                index, coords[j] = divmod(index, q)
            return tuple(coords)
        index -= width
        width *= q
    raise ValueError("Invalid projective point index")


def exponents(total, slots):
    tick()
    if slots == 1:
        yield (total,)
    else:
        for i in range(total+1):
            tick()
            for tail in exponents(total-i, slots-1):
                tick()
                yield (i,) + tail


def direct_rank(q, m, d, ids):
    basis = {}
    if q == 2:
        ones = [0] * (m+1)
        for j, z in enumerate(ids):
            tick()
            for i, a in enumerate(point(q, m, z)):
                ones[i] |= a << j
        for e in exponents(d, m+1):
            tick()
            row = (1 << len(ids)) - 1
            for i, power in enumerate(e):
                if power:
                    row &= ones[i]
            while row:
                tick()
                pivot = row.bit_length()-1
                if pivot not in basis:
                    basis[pivot] = row
                    break
                row ^= basis[pivot]
    else:
        F = field(q)
        for e in exponents(d, m+1):
            tick()
            row = []
            for z in ids:
                tick()
                v = 1
                for a, power in zip(point(q, m, z), e):
                    v = F.mul[v][F.powers[a][power]]
                row.append(v)
            for i in range(len(row)-1, -1, -1):
                tick()
                if not row[i]:
                    continue
                if i not in basis:
                    basis[i] = row
                    break
                old = basis[i]
                factor = F.mul[row[i]][F.inv[old[i]]]
                for j in range(i+1):
                    tick()
                    row[j] = F.sub[row[j]][F.mul[factor][old[j]]]
    return len(basis)


def verify(q, m, d, r, proposed_B, ids):
    require(m >= 1 and d >= 1, "Invalid candidate parameters")
    F = field(q)  # Also rejects unsupported field orders.
    N, k, B = literal_prediction(q, m, d, r)
    require(1 <= r <= k and B == proposed_B, "Independent bound mismatch")
    require(direct_rank(q, m, d, range(N)) == k, "Full matrix rank mismatch")
    witness = dict(q=q, m=m, d=d, r=r, B=B, rank_G=k)
    if q == 8:
        witness["field"] = "Polynomial bits modulo X^3+X+1 over F2"
    elif q == 9:
        witness["field"] = "a+3b encodes a+bX modulo X^2+1 over F3"
    if ids is not None:
        require(len(set(ids)) == len(ids) and all(0 <= z < N for z in ids),
                "Invalid vanishing set")
        rank = direct_rank(q, m, d, ids)
        require(k-rank == r and N-len(ids) < B, "Direct refutation failed")
        witness.update(rank_G_Z=rank, support_upper_bound=N-len(ids))
    else:
        # A weight ABOVE B needs a universal check, not one subcode. It is
        # enough to check size N-B: every larger zero set contains one.
        size = N-B
        minimum, count, attaining = k+1, 0, None
        for subset in combinations(range(N), size):
            tick()
            rank = direct_rank(q, m, d, subset)
            require(rank > k-r, "A subset invalidated the above-bound candidate")
            count += 1
            if rank < minimum:
                minimum, attaining = rank, subset
        require(attaining is not None, "Empty exhaustive verification")
        ids = attaining
        witness.update(exhaustive_subset_size=size, subsets_verified=count,
                       minimum_restricted_rank=minimum)
    witness["Z"] = [point(q, m, z) for z in ids]
    return witness


def main():
    global deadline
    status, witness, verifying = "none_found", None, False
    note = "No counterexample was found in the stated search."
    try:
        try:
            search()
        except Candidate as candidate:
            verifying = True
            deadline = START + 875
            witness = verify(*candidate.args)
            status = "counterexample"
            note = "Direct homogeneous evaluation and independent bound computation verified the discrepancy."
    except TimeUp:
        if verifying:
            status = "error"
            note = "Time expired before a candidate could be independently verified."
        else:
            note = "The search reached its time cutoff without a verified counterexample."
    except Exception as exc:
        status = "error"
        note = f"The computation stopped with {type(exc).__name__}: {exc}."
    checked = (
        "Completed units only, apart from any separately verified witness: "
        "q=2, both directions for every r=1..k, (m,d)="
        + json.dumps(binary_done, separators=(",", ":"))
        + "; m=2, smaller-support witness test for all r and every Z consisting "
          "of an affine coordinate down-set plus any infinity subset, "
          "(q,d,number of completed diagonal masks)="
        + json.dumps(plane_done, separators=(",", ":"))
        + "; completed masks are 0 through count-1, bit i denoting inclusion "
          "of affine index (d-q+1+i,q-1-i); field indices are residues for "
          "primes, polynomial bits for 8, and a+3b for a+bX for 9."
    )
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note),
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
```
