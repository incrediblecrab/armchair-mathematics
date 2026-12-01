```python
from time import monotonic

START = monotonic()
SEARCH_END = START + 810
VERIFY_END = START + 890
deadline = SEARCH_END

import json
from array import array
from collections import Counter, OrderedDict, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial


class OutOfTime(Exception):
    pass


def tick():
    if monotonic() >= deadline:
        raise OutOfTime


def eligible(T, k):
    d = min(abs(k - t) for t in T)
    return d >= 2 and (
        T[0] < k < T[-1]
        or all(b - a > 1 for a, b in zip(T, T[1:]))
        or (len(T) == 2 and T[1] == T[0] + 1 and d >= 3)
    )


def adjacent_complement_mask(n, T):
    return sum(1 << i for i in range(n - 1) if i not in T and i + 1 not in T)


def delete_letters(seq, k):
    return bytes(x - (x > k) for x in seq if x != k)


def one_based(seq):
    return [x + 1 for x in seq]


class Group:
    """Permutations have lexicographic IDs; polynomial tuples are low degree first."""

    def __init__(self, n):
        self.n = n
        self.p = list(map(bytes, permutations(range(n))))
        self.idx = {p: i for i, p in enumerate(self.p)}
        N = len(self.p)
        b = n - 1
        self.step = [array("I", [0]) * N for _ in range(b)]
        self.inv = array("I")
        self.length = bytearray()
        self.R = bytearray()
        self.L = bytearray()
        self.rank = []
        self.buckets = defaultdict(list)
        self.hist = Counter()
        self.smooth_flag = bytearray(N)
        self.quads = list(combinations(range(n), 4))
        self.sup = [tuple(j for j in range(1 << b) if j & i == i)
                    for i in range(1 << b)]

        # Each five-bit lane holds a prefix rank (#values >= a threshold).
        # A negative lane difference sets a guard bit at the first borrow.
        self.guard = sum(16 << (5 * j) for j in range(b * b))
        ones = [sum(1 << (5 * j) for j in range(v)) for v in range(n)]
        pop = [bin(j).count("1") for j in range(1 << n)]
        for w, p in enumerate(self.p):
            if w % 512 == 0:
                tick()
            seen = length = left = right = rank = row = 0
            inverse = bytearray(n)
            for i, v in enumerate(p):
                length += v - pop[seen & ((1 << v) - 1)]
                if seen & (2 << v):
                    left |= 1 << v
                if i and p[i - 1] > v:
                    right |= 1 << (i - 1)
                    q = p[:i - 1] + p[i - 1:i + 1][::-1] + p[i + 1:]
                    z = self.idx[q]
                    self.step[i - 1][w] = z
                    self.step[i - 1][z] = w
                inverse[v] = i
                seen |= 1 << v
                if i < b:
                    row += ones[v]
                    rank = (rank << (5 * b)) | row
            self.rank.append(rank)
            self.inv.append(self.idx[bytes(inverse)])
            self.length.append(length)
            self.L.append(left)
            self.R.append(right)
            self.hist[left | right] += 1
            self.buckets[(left << b) | right].append(w)

    def le(self, x, w):
        return ((self.rank[w] - self.rank[x]) & self.guard) == 0

    def smooth(self, w):
        flag = self.smooth_flag[w]
        if not flag:
            # Type A smoothness criterion: avoid 3412 and 4231.
            p = self.p[w]
            flag = 1
            for i, j, k, l in self.quads:
                if p[k] < p[l] < p[i] < p[j] or p[l] < p[j] < p[k] < p[i]:
                    flag = 2
                    break
            self.smooth_flag[w] = flag
        return flag == 1

    def maximal(self, x, w):
        # P(x,w) is unchanged by a left/right simple reflection descending w
        # on the corresponding side. Raise x to its double-coset maximum.
        r, l = self.R[w], self.L[w]
        while True:
            m = r & ~self.R[x]
            if m:
                x = self.step[(m & -m).bit_length() - 1][x]
                continue
            m = l & ~self.L[x]
            if not m:
                return x
            x = self.inv[self.step[(m & -m).bit_length() - 1][self.inv[x]]]

    def poly(self, x, w):
        if not self.le(x, w):
            return ()
        if self.length[w] - self.length[x] <= 2 or self.smooth(w):
            return (1,)
        x = self.maximal(x, w)
        if self.length[w] - self.length[x] <= 2:
            return (1,)
        return self.core(x, w)

    @lru_cache(maxsize=180000)
    def core(self, x, w):
        tick()
        s = (self.R[w] & -self.R[w]).bit_length() - 1
        u = self.step[s][w]
        # x is maximal, so xs < x. This is the ordinary right KL recursion.
        a = self.poly(self.step[s][x], u)
        if not self.le(x, u):
            return a
        b = self.poly(x, u)
        f = list(a) + [0] * max(0, len(b) + 1 - len(a))
        for i, c in enumerate(b, 1):
            f[i] += c
        for z, shift, mu in self.corrections(w):
            h = self.poly(x, z)
            if h:
                if len(f) < shift + len(h):
                    f.extend([0] * (shift + len(h) - len(f)))
                for i, c in enumerate(h, shift):
                    f[i] -= mu * c
        while f and not f[-1]:
            f.pop()
        return tuple(f)

    @lru_cache(maxsize=16000)
    def corrections(self, w):
        tick()
        s = (self.R[w] & -self.R[w]).bit_length() - 1
        u = self.step[s][w]
        p = self.p[u]
        out = []
        # At gap one, mu=1 for each strong Bruhat coatom.
        for i, a in enumerate(p):
            for j in range(i + 1, self.n):
                b = p[j]
                if a <= b or any(b < v < a for v in p[i + 1:j]):
                    continue
                q = bytearray(p)
                q[i], q[j] = b, a
                z = self.idx[bytes(q)]
                if self.R[z] & (1 << s):
                    out.append((z, 1, 1))
        if not self.smooth(u):
            # For odd gap >1, a nonmaximal z has mu=0: raising z preserves
            # P(z,u) but lowers its degree bound below the requested degree.
            for l in self.sup[self.L[u]]:
                tick()
                prefix = l << (self.n - 1)
                for r in self.sup[self.R[u] | (1 << s)]:
                    for z in self.buckets.get(prefix | r, ()):
                        gap = self.length[u] - self.length[z]
                        if gap < 3 or not (gap & 1) or not self.le(z, u):
                            continue
                        h = self.core(z, u)
                        j = gap // 2
                        if j < len(h) and h[j]:
                            out.append((z, j + 1, h[j]))
        return tuple(out)

    def terms(self, cycle):
        rest = [i for i in range(self.n) if i not in cycle]
        p = bytearray(range(self.n))
        for i, t in enumerate(cycle):
            p[t] = cycle[(i + 1) % len(cycle)]
        out = []
        for image in permutations(rest):
            inversions = sum(a > b for a, b in combinations(image, 2))
            for i, v in zip(rest, image):
                p[i] = v
            out.append((self.idx[bytes(p)], (-1) ** (inversions & 1)))
        return out

    def coefficient(self, terms, w):
        # Sorting the complementary images lowers in strong Bruhat order.
        if not self.le(terms[0][0], w):
            return 0
        if self.smooth(w):
            return sum(e for x, e in terms if self.le(x, w))
        weights = defaultdict(int)
        for x, e in terms:
            if self.le(x, w):
                weights[self.maximal(x, w)] += e
        total = 0
        for x, e in weights.items():
            if e:
                value = 1 if self.length[w] - self.length[x] <= 2 else sum(self.core(x, w))
                total += e * value
        return total

    def table_cost(self, T):
        mask = adjacent_complement_mask(self.n, T)
        return factorial(self.n - len(T)) * sum(
            count for m, count in self.hist.items() if not (m & mask)
        )


def relevant_rows(G, H, T, k):
    # A descent on adjacent complementary letters pairs opposite signs with
    # identical KL polynomials. Test cancellation on each side separately.
    mask = adjacent_complement_mask(G.n, T)
    small_mask = adjacent_complement_mask(H.n, delete_letters(T, k))
    rows = []
    for w, p in enumerate(G.p):
        if w % 1024 == 0:
            tick()
        big_ok = not ((G.L[w] | G.R[w]) & mask)
        u = -1
        if p[k] == k:
            z = H.idx[delete_letters(p, k)]
            if not ((H.L[z] | H.R[z]) & small_mask):
                u = z
        if big_ok or u >= 0:
            rows.append((w, big_ok, u))
    rows.sort(key=lambda row: G.length[row[0]])  # Stable: lexicographic tie break.
    return rows


def clear_caches():
    Group.core.cache_clear()
    Group.corrections.cache_clear()


def search(done, active):
    G = None
    for n in range(6, 10):
        jobs = [(T, k) for m in (4, 5) for T in combinations(range(n), m)
                for k in range(n) if k not in T and eligible(T, k)]
        n_start = len(done)
        if jobs:
            clear_caches()
            H = G if G is not None and G.n == n - 1 else Group(n - 1)
            G = Group(n)
            jobs.sort(key=lambda j: (G.table_cost(j[0]) +
                                     H.table_cost(delete_letters(j[0], j[1])), j))
        for T, k in jobs:
            rows = relevant_rows(G, H, T, k)
            block = f"n={n}, T={one_based(T)}, k={k + 1}"
            block_start = len(done)
            for tail in permutations(T[1:]):
                tick()
                cycle = (T[0],) + tail
                label = f"{block}, cycle={one_based(cycle)}"
                active[:] = [label, None]
                terms = G.terms(cycle)
                small_terms = H.terms(delete_letters(cycle, k))
                for i, (w, big_ok, u) in enumerate(rows):
                    if i % 64 == 0:
                        tick()
                    a = G.coefficient(terms, w) if big_ok else 0
                    b = H.coefficient(small_terms, u) if u >= 0 else 0
                    active[1] = (G.length[w], w)
                    if a != b:
                        return n, T, k, cycle, G.p[w], a, b
                done.append(label + ": all w")
                active.clear()
            done[block_start:] = [block + ": all cycles and w"]
        done[n_start:] = [f"n={n}: all eligible T,k,cycles and all w"]
    return None


def independent_column(w):
    # Construct the self-dual KL basis in the normalized standard Hecke basis.
    # Its x-coordinate is v^(length(w)-length(x)) P_{x,w}(v^-2).
    # This verifier uses neither the search's Bruhat tests nor its KL recursion.
    n = len(w)
    identity = bytes(range(n))
    tables = []
    for s in range(n - 1):
        t = bytearray(range(256))
        t[s], t[s + 1] = s + 1, s
        tables.append(bytes(t))
    cache = OrderedDict()
    cached_size = 0

    def add(dst, p, h, multiplier):
        f = dst.setdefault(p, [])
        if len(f) < len(h):
            f.extend([0] * (len(h) - len(f)))
        for j, c in enumerate(h):
            f[j] += multiplier * c

    def column(p):
        nonlocal cached_size
        tick()
        if p == identity:
            return {p: [1]}
        if p in cache:
            cache.move_to_end(p)
            return cache[p]
        for table in reversed(tables):
            u = p.translate(table)
            if u < p:
                break
        else:
            raise ArithmeticError("nonidentity permutation has no left descent")

        # Multiply on the left by the self-dual simple element H_s + v.
        out = {}
        for j, (x, h) in enumerate(column(u).items()):
            if j % 256 == 0:
                tick()
            y = x.translate(table)
            add(out, y, h, 1)
            if y > x:
                add(out, x, [0] + h, 1)
            else:
                if h[0]:
                    raise ArithmeticError("unexpected negative Hecke degree")
                add(out, x, h[1:], 1)

        # Remove lower constant terms. A canonical column has constant term
        # only at its own index, so these subtractions do not interfere.
        bad = [(z, h[0]) for z, h in out.items() if z != p and h and h[0]]
        for z, c in bad:
            for j, (x, h) in enumerate(column(z).items()):
                if j % 256 == 0:
                    tick()
                add(out, x, h, -c)
        if len(out) <= 50000:
            while cached_size + len(out) > 50000:
                cached_size -= len(cache.popitem(last=False)[1])
            cache[p] = out
            cached_size += len(out)
        return out

    return column(w)


def direct_sum(w, mapping):
    column = independent_column(w)
    rest = sorted(set(range(len(w))) - mapping.keys())
    answer = 0
    for image in permutations(rest):
        tick()
        v = dict(mapping)
        v.update(zip(rest, image))
        key = bytes(v[i] for i in range(len(w)))
        parity = sum(v[i] > v[j] for i in rest for j in rest if i < j) % 2
        value = sum(column.get(key, ()))  # v=1 in the normalized basis.
        answer += -value if parity else value
    return answer


def verify(candidate):
    n, T, k, cycle, w, a, b = candidate
    S = set(T)
    mapping = dict(zip(cycle, cycle[1:] + cycle[:1]))
    distance = min(abs(t - k) for t in S)
    if not (sorted(w) == list(range(n)) and 0 <= k < n and k not in S
            and S <= set(range(n)) and len(S) == len(cycle) and set(cycle) == S
            and distance >= 2 and (
                min(S) < k < max(S) or all(t + 1 not in S for t in S)
                or (distance >= 3 and any(mapping.get(t + 1) == t
                                          and mapping[t] == t + 1 for t in S)))):
        raise ArithmeticError("candidate does not satisfy the hypotheses")
    before = direct_sum(w, mapping)
    expected = 0
    if w[k] == k:
        keep = [i for i in range(n) if i != k]
        rank = {v: i for i, v in enumerate(keep)}
        reduced_w = bytes(rank[w[i]] for i in keep)
        expected = direct_sum(reduced_w, {rank[i]: rank[j] for i, j in mapping.items()})
    if (before, expected) != (a, b) or before == expected:
        raise ArithmeticError("independent signed sum did not confirm the candidate")
    return {"n": n, "T": one_based(T), "gamma_cycle": one_based(cycle),
            "k": k + 1, "w_one_line": one_based(w), "A": before,
            "required_A": expected}


def main():
    global deadline
    done, active = [], []
    candidate = witness = None
    try:
        candidate = search(done, active)
        if candidate is None:
            status = "none_found"
            note = "The four- and five-cycle search finished without a discrepancy."
        else:
            deadline = VERIFY_END
            clear_caches()
            witness = verify(candidate)
            status = "counterexample"
            note = "An independent Hecke-basis construction confirmed the unequal signed sums."
    except OutOfTime:
        if candidate is None:
            status = "none_found"
            note = "The search reached its time budget without finding a discrepancy in the stated range."
        else:
            status = "error"
            note = "Independent verification reached its time budget before confirming a discrepancy."
    except Exception as exc:
        status = "error"
        note = f"Computation failed with {type(exc).__name__}: {exc}."

    if active and active[1] is not None:
        done.append(f"{active[0]}: all w through (inversion count, zero-based "
                    f"lexicographic rank)={active[1]} inclusive")
    checked = "|T| in {4,5}; " + ("; ".join(done) if done else "no completed comparisons")
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
