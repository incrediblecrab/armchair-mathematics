```python
import time

START = time.monotonic()
DEADLINE = START + 860
import itertools
import json


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def paced(iterable):
    for item in iterable:
        tick()
        yield item


def windows(n, depth):
    # Right multiplication swaps positions periodically. It changes inversion
    # length by one. Every nonidentity window has a descent: a strictly
    # increasing bijection of Z is a translation, and normalization fixes it.
    # Undoing the least descent thus defines a unique parent, without a visited set.
    def walk(w, word):
        tick()
        if len(word) == depth:
            yield w, word
            return
        for i in range(n):
            if i == n - 1:
                if w[-1] > w[0] + n:
                    continue
                v = (w[-1] - n,) + w[1:-1] + (w[0] + n,)
            else:
                if w[i] > w[i + 1]:
                    continue
                v = w[:i] + (w[i + 1], w[i]) + w[i + 2:]
            if not any(v[j] > v[j + 1] for j in range(i)):
                yield from walk(v, word + (i,))

    yield from walk(tuple(range(1, n + 1)), ())


def inverse_window(w):
    n = len(w)
    p = [0] * n
    for j, v in enumerate(w, 1):
        q, r = divmod(v - 1, n)
        p[r] = j - q * n

    def inv(x):
        q, r = divmod(x - 1, n)
        return p[r] + q * n

    return inv


def source_rows(n, k, inv, edges):
    # Canonical representative: first entry in [n]. All later entries are
    # inverted with the first. Equal residues cannot occur in a decreasing
    # inverse-position sequence. The edge lists have only depth entries TOTAL.
    rows = {}
    for a in range(1, n + 1):
        for tail in paced(itertools.combinations(edges[a], k - 1)):
            if all(inv(x) > inv(y) for x, y in zip(tail, tail[1:])):
                rows[(a,) + tail] = 1 << len(rows)
    return rows


def formulas(n, k, inv, rows):
    # A clause (p,q) has positive-variable mask p and negative-variable mask q.
    source, finite = set(), set()

    def put(p, q, ordinary):
        source.add((p, q))
        if ordinary:
            finite.add((p, q))
        if len(source) > 32768:
            raise RuntimeError("single-window clause limit exceeded")

    def canonical(t):
        shift = ((t[0] - 1) // n) * n
        return tuple(v - shift for v in t)

    groups = {}
    for x, xb in paced(rows.items()):
        for i in range(1, k):
            yb = rows.get(x[:i] + tuple(v + n for v in x[i:]))
            if yb is not None:
                if (k - i) % 2:
                    put(xb, yb, False)
                else:
                    put(yb, xb, False)

        # Glue two inverted facets along their common (nonempty) facet.
        # If both extra entries occupy slot j, they are adjacent in the
        # union. Every other pair is inverted because it belongs to a facet.
        for j in range(k):
            common = x[:j] + x[j + 1:]
            shift = ((common[0] - 1) // n) * n
            common = tuple(v - shift for v in common)
            extra = x[j] - shift
            group = groups.setdefault((j, common), [])
            for other, ob in paced(group):
                if (extra - other) % n == 0:
                    continue
                if other < extra:
                    lo, hi, lb, hb = other, extra, ob, xb
                else:
                    lo, hi, lb, hb = extra, other, xb, ob
                inverted = inv(lo) > inv(hi)
                if inverted and j != 0:
                    continue  # Generate each full packet only at its first slot.
                z = common[:j] + (lo, hi) + common[j:]
                # The common facet starts in [n], so only the current translate
                # could put the entire packet in [n].
                ordinary = z[0] >= 1 and z[-1] <= n
                if inverted:
                    bits = [rows[canonical(z[:i] + z[i + 1:])]
                            for i in range(k + 1)]
                    for a, b, c in itertools.combinations(bits, 3):
                        put(a | c, b, ordinary)  # forbid 010
                        put(b, a | c, ordinary)  # forbid 101
                elif (k - (j + 1)) % 2:
                    put(hb, lb, ordinary)
                else:
                    put(lb, hb, ordinary)
            group.append((extra, xb))
    return source, finite


def project(clauses, drop):
    # Exact existential elimination: retain clauses not mentioning v and all
    # nontautological resolvents across v. A cap switches algorithms, never
    # approximates the projection.
    while drop and clauses:
        tick()
        v = drop & -drop
        drop ^= v
        pos, neg, rest = [], [], set()
        for p, q in paced(clauses):
            if p & v:
                pos.append((p ^ v, q))
            elif q & v:
                neg.append((p, q ^ v))
            else:
                rest.add((p, q))
        if len(pos) * len(neg) > 4096:
            return None
        for p, q in paced(pos):
            for r, s in paced(neg):
                a, b = p | r, q | s
                if not a & b:
                    rest.add((a, b))
                    if len(rest) > 512:
                        return None
        clauses = rest
    return clauses


def model(clauses, yes, no):
    # Integer mask of one model, or None. Unneeded variables are set false.
    while True:
        tick()
        changed = False
        branch = 0
        for p, q in paced(clauses):
            if p & yes or q & no:
                continue
            free = (p | q) & ~(yes | no)
            if not free:
                return None
            b = free & -free
            if free == b:
                if p & b:
                    yes |= b
                else:
                    no |= b
                changed = True
            elif not branch:
                branch = b
        if not changed:
            break
    if not branch:
        return yes
    first = model(clauses, yes, no | branch)
    return first if first is not None else model(clauses, yes | branch, no)


def missing(source, finite, base, ordinary, live):
    projected = None if base is None else project(base, ordinary ^ live)
    if projected is not None and projected.issubset(finite):
        return None

    # In a finite clause the participating deleted facets together contain
    # every entry of its packet. Thus it belongs to A's tests iff all its
    # variables survive. Ranking A preserves both value and inverse-position
    # comparisons. In particular NO suffix-shift rule is imposed on the target.
    target = [(p, q) for p, q in paced(finite) if not (p | q) & ~live]
    if projected is not None:
        # Failure iff a consistent target falsifies some projected clause.
        for p, q in paced(projected):
            if (p, q) not in finite:
                t = model(target, q, p)
                if t is not None:
                    return t
    else:
        # Space-bounded fallback: stream submasks, never a truth table.
        # Empty and full always extend by the corresponding constant family.
        t = (live - 1) & live
        while t:
            tick()
            if all(p & t or q & ~t for p, q in paced(target)):
                if model(source, t, live ^ t) is None:
                    return t
            t = (t - 1) & live
    return None


def search(progress):
    # No computational range was reported. Search the suggested ball, also
    # including n=2,3. Strict reading: k runs through n even when k>m;
    # then the target consists only of the empty family. A=[n] is NOT tested.
    for depth in range(13):
        for n in range(2, 8):
            labels = tuple(range(1, n + 1))
            for w, word in windows(n, depth):
                tick()
                inv = inverse_window(w)
                lower = min(inv(a) - a for a in labels)
                # inv(b) >= b+lower; an inversion from a needs inv(b)<inv(a).
                edges = {a: tuple(b for b in range(a + 1, inv(a) - lower)
                                  if inv(b) < inv(a)) for a in labels}
                if sum(map(len, edges.values())) != depth:
                    raise RuntimeError("affine inversion length disagrees with traversal")
                for k in range(2, n + 1):
                    prefix = (depth, n, word, k)
                    last_a = labels[1:]
                    if k >= n - 1:
                        # Every proper target has at most one possible tuple.
                        progress[0] = prefix + (last_a,)
                        continue
                    rows = source_rows(n, k, inv, edges)
                    ordinary = 0
                    uses = [0] * (n + 1)
                    for x, bit in paced(rows.items()):
                        if x[-1] <= n:
                            ordinary |= bit
                            for a in x:
                                uses[a] |= bit
                    if ordinary.bit_count() <= 1:
                        progress[0] = prefix + (last_a,)
                        continue

                    source, finite = formulas(n, k, inv, rows)
                    base = project(source, ((1 << len(rows)) - 1) ^ ordinary)
                    seen = set()
                    for m in range(1, n):
                        if m <= k:
                            progress[0] = prefix + (labels[-m:],)
                            continue
                        for A in paced(itertools.combinations(labels, m)):
                            live = ordinary
                            for a in labels:
                                if a not in A:
                                    live &= ~uses[a]
                            if live.bit_count() > 1 and live not in seen:
                                t = missing(source, finite, base, ordinary, live)
                                if t is not None:
                                    rank = {a: i for i, a in enumerate(A, 1)}
                                    u = tuple(rank[a] for a in sorted(A, key=inv))
                                    T = [tuple(rank[a] for a in x)
                                         for x, b in paced(rows.items()) if t & b]
                                    return dict(n=n, k=k, window=w, A=A, u=u, T=T), prefix + (A,)
                                if len(seen) == 64:
                                    seen.clear()
                                seen.add(live)
                            progress[0] = prefix + (A,)
    return None


def verify(witness):
    # Independent verifier: enumerate integer tuples by a displacement bound,
    # not by inverted-edge generation or gluing. Inspect the literal tests on
    # partial families, not the search CNF, projections, or SAT solver.
    n, k, w = witness["n"], witness["k"], tuple(witness["window"])
    A, u = tuple(witness["A"]), tuple(witness["u"])
    m = len(A)
    if not (len(w) == n and len({v % n for v in w}) == n
            and 2 * sum(w) == n * (n + 1) and 1 < k <= n
            and 1 <= m < n and tuple(sorted(set(A))) == A
            and A[0] >= 1 and A[-1] <= n):
        raise ValueError("witness violates a domain condition")

    def position(x):
        for j, v in enumerate(w, 1):
            if (x - v) % n == 0:
                return j + x - v
        raise ValueError("no inverse position")

    expected = tuple(1 + A.index(a) for a in sorted(A, key=position))
    if u != expected:
        raise ValueError("incorrect standardized permutation")
    D = max(abs(v - j) for j, v in enumerate(w, 1))

    def direct(periodic):
        size = n if periodic else m
        pos = position if periodic else lambda x: 1 + u.index(x)

        def tuples(r):
            for a in range(1, size + 1):
                # For k>=2 every required source tuple has inverted endpoints:
                # in test (2) its length is >=3 and its exception is adjacent.
                # |w^{-1}(z)-z|<=D, hence last-first < 2D.
                stop = a + 2 * D if periodic else size + 1
                for tail in paced(itertools.combinations(range(a + 1, stop), r - 1)):
                    z = (a,) + tail
                    if len({v % size for v in z}) == r:
                        yield z

        variables = []
        for z in tuples(k):
            p = tuple(map(pos, z))
            if all(a > b for a, b in zip(p, p[1:])):
                variables.append(z)
        ids = {x: 1 << i for i, x in enumerate(paced(variables))}
        rules = []

        def facet(z, i):
            x = z[:i] + z[i + 1:]
            if periodic:
                offset = x[0] - (1 + (x[0] - 1) % n)
                x = tuple(v - offset for v in x)
            return ids[x]

        for z in tuples(k + 1):
            p = tuple(map(pos, z))
            bad = [(i, j) for i in range(k) for j in range(i + 1, k + 1)
                   if p[i] < p[j]]
            if not bad:
                rules.append(tuple(facet(z, i) for i in range(k + 1)))
            elif len(bad) == 1:
                j, h = bad[0]
                if h == j + 1:
                    omit_lo, omit_hi = facet(z, j), facet(z, h)
                    rules.append((omit_hi, omit_lo) if (k - h) % 2
                                 else (omit_lo, omit_hi))
        if periodic:
            for x, b in paced(ids.items()):
                for i in range(1, k):
                    y = tuple(v if j < i else v + n for j, v in enumerate(x))
                    if y in ids:
                        rules.append((ids[y], b) if (k - i) % 2 else (b, ids[y]))
        return variables, ids, rules

    def violation(rules, yes, no):
        # Return the clause witnessing a forced violation, if any. Two-entry
        # rules are implications; packets have at least three entries.
        for rule in paced(rules):
            if len(rule) == 2:
                a, b = rule
                if a & yes and b & no:
                    return b, a
            else:
                first = middle = 0
                for bit in rule:
                    if not bit & (yes | no):
                        continue
                    if not first:
                        first = bit
                    elif bool(bit & yes) != bool(first & yes):
                        middle = bit
                    elif middle:
                        return ((middle, first | bit) if bit & yes
                                else (first | bit, middle))
        return None

    _, target_ids, target_rules = direct(False)
    T = {tuple(x) for x in paced(witness["T"])}
    if len(T) != len(witness["T"]) or not T.issubset(target_ids):
        raise ValueError("target contains a duplicate or noninversion tuple")
    t = sum(target_ids[x] for x in paced(T))
    if violation(target_rules, t, ((1 << len(target_ids)) - 1) ^ t) is not None:
        raise ValueError("target family fails a consistency test")

    variables, ids, rules = direct(True)
    yes = no = 0
    for x, b in paced(ids.items()):
        for a in A:
            shift = a - x[0]
            if shift % n == 0 and all(v + shift in A for v in x):
                ranked = tuple(1 + A.index(v + shift) for v in x)
                if ranked not in target_ids:
                    raise ValueError("deletion did not produce a target inversion")
                if ranked in T:
                    yes |= b
                else:
                    no |= b
                break

    full = (1 << len(ids)) - 1
    proof = []

    def refute(y, f):
        tick()
        conflict = violation(rules, y, f)
        if conflict is not None:
            return conflict
        free = full & ~(y | f)
        if not free:
            raise ValueError("independent verifier found a consistent extension")
        b = free & -free
        lp, ln = refute(y, f | b)
        if not lp & b:
            return lp, ln
        rp, rn = refute(y | b, f)
        if not rn & b:
            return rp, rn
        resolvent = ((lp ^ b) | rp, ln | (rn ^ b))
        if len(proof) >= 32768:
            raise RuntimeError("verification proof size limit exceeded")
        proof.append(resolvent)
        return resolvent

    p, q = refute(yes, no)
    if p & ~no or q & ~yes:
        raise ValueError("final conflict is not falsified by deletion units")
    if not proof or proof[-1] != (0, 0):
        proof.append((0, 0))
    return {
        "variables": variables,
        "rup_masks": proof,
        "encoding": (
            "Bit i denotes variables[i]. Each [p,q] is a clause with positive "
            "mask p and negative mask q. Initial clauses forbid every alternating "
            "triple of each source packet, encode each source implication, and "
            "include all deletion units for T. The listed additions are reverse "
            "unit propagation steps ending in the empty clause."
        ),
    }


def main():
    global DEADLINE
    progress = [None]
    witness = None
    verifying = False
    try:
        result = search(progress)
        if result is None:
            status, note = "none_found", "The entire specified search ball was exhausted."
        else:
            verifying = True
            DEADLINE = START + 885
            candidate, key = result
            candidate["unsatisfiability_certificate"] = verify(candidate)
            witness, progress[0] = candidate, key
            status, note = "counterexample", "Direct verification refuted every extension of the displayed consistent target."
    except Deadline:
        if verifying:
            status, note = "error", "Independent verification did not finish before its deadline."
        else:
            status, note = "none_found", "The search deadline ended the reported prefix."
    except Exception as exc:
        status, note = "error", f"{type(exc).__name__}: {exc}."

    if progress[0] is None:
        checked = "No complete (window,k,A) case."
    else:
        checked = (
            "Inclusive prefix through (length,n,word,k,A)="
            + json.dumps(progress[0], separators=(",", ":"))
            + "; length 0..12 then n=2..7 ascending, all windows of that length "
              "in lexicographic canonical-word order (undo least right descents, "
              "then reverse; swap i exchanges periodic positions i+1,i+2 for "
              "0<=i<n), k=2..n ascending, nonempty proper A by size then lexicographically."
        )
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note),
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
```
