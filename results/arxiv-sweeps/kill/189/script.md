```python
import time

DEADLINE = time.monotonic() + 885  # Leave time for unwinding and printing JSON.

import json
from math import gcd, isqrt


class Cutoff(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Cutoff


def watched(items):
    for item in items:
        tick()
        yield item


def bits(mask):
    while mask:
        tick()
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def invariant_types(n, previous=1):
    # Nontrivial invariant factors d1 | d2 | ...; try the cyclic group first.
    tick()
    if n == 1:
        yield ()
        return
    yield (n,)
    for d in watched(range(max(2, previous), isqrt(n) + 1)):
        if d % previous == 0 and n % (d * d) == 0:
            for tail in invariant_types(n // d, d):
                yield (d,) + tail


def digits(x, moduli):
    v = []
    for d in moduli:
        x, r = divmod(x, d)
        v.append(r)
    return tuple(v)


def vector_sum(a, b, moduli):
    return tuple((x + y) % d for x, y, d in zip(a, b, moduli))


def arithmetic(k, moduli):
    full = (1 << k) - 1
    if len(moduli) <= 1:
        add = [[(x + y) % k for y in range(k)] for x in watched(range(k))]

        def shift(mask, x):
            return ((mask << x) & full) | (mask >> (k - x))
    else:
        vectors = [digits(x, moduli) for x in watched(range(k))]
        index = {v: i for i, v in enumerate(vectors)}
        add = [[index[vector_sum(a, b, moduli)] for b in vectors]
               for a in watched(vectors)]

        def shift(mask, x):
            if x == 0:
                return mask
            return sum(1 << add[x][y] for y in bits(mask))

    return add, shift, [row.index(0) for row in watched(add)]


def search(k, moduli):
    # Strict reading: all abelian group types are allowed, surjection between
    # these equal finite sizes means bijection, and ij is NOT reduced modulo k.
    # The equation at (1,1) forces f(1)=0. Factoring n then forces every f(n)
    # from the prime images; conversely these forced values obey every equation.
    add, shift, neg = arithmetic(k, moduli)
    full = (1 << k) - 1
    largest = [0] * (k + 1)
    primes = []
    for p in watched(range(2, k + 1)):
        if largest[p] == 0:
            primes.append(p)
            for n in watched(range(p, k + 1, p)):
                largest[n] = p

    core, bins = [], {}
    for p in watched(primes):
        if p * p > k:
            # These disjoint blocks are p,2p,...,mp. All multipliers are
            # core-smooth. Primes with the same m have interchangeable blocks.
            bins.setdefault(k // p, []).append(p)
            continue
        levels, terms = [], []
        for n in watched(range(p, k + 1, p)):
            if largest[n] != p:
                continue
            terms.append((n, n // p))
            q, e = n, 0
            while q % p == 0:
                tick()
                q //= p
                e += 1
            if e > len(levels):
                levels.append([])  # p**e occurs before any larger such n.
            levels[e - 1].append(q)

        # For each as-yet undetermined t <= k//q, all t*j with earlier
        # smooth j <= q are also undetermined. Their translate must fit in
        # the free set, and distinct t need distinct translation anchors.
        bounds = [(q, sum(largest[t] >= p for t in range(2, k // q + 1)))
                  for q in watched(levels[0]) if q > 1]
        core.append((terms, levels, bounds))

    f = [-1] * (k + 1)
    f[1] = 0
    max_m = max(bins, default=1)
    demand = [0, 0] + [sum(len(ps) * (m // j) for m, ps in bins.items())
                       for j in watched(range(2, max_m + 1))]

    def pack(free):
        chosen = {m: [] for m in bins if m >= 3}

        def finish(left):
            answer = f[:]
            for m, anchors in watched(chosen.items()):
                for p, x in watched(zip(bins[m], anchors)):
                    for j in watched(range(1, m + 1)):
                        answer[p * j] = add[x][f[j]]

            # Size-two blocks need a matching in cycles of translation by
            # f(2), restricted to free vertices. Take an end edge of a path
            # if possible, otherwise any cycle edge. Either belongs to some
            # maximum matching, including for a cycle of length two.
            for p in watched(bins.get(2, ())):
                a = f[2]
                edges = left & shift(left, neg[a])
                if not edges:
                    return None
                ends = edges & ~shift(left, a)
                candidates = ends or edges
                x = (candidates & -candidates).bit_length() - 1
                y = add[x][a]
                answer[p], answer[2 * p] = x, y
                left ^= (1 << x) | (1 << y)

            for p in watched(bins.get(1, ())):
                if not left:
                    raise ArithmeticError("missing singleton image")
                bit = left & -left
                answer[p] = bit.bit_length() - 1
                left ^= bit
            if left:
                raise ArithmeticError("unfilled group elements")
            return answer

        def place(left, need):
            tick()
            anchors = left
            pick, domain, slack = 0, 0, k + 1
            for j in watched(range(2, max_m + 1)):
                if not need[j]:
                    break
                anchors &= shift(left, neg[f[j]])
                # Each remaining m-block contains floor(m/j) distinct anchors
                # of a translate of f(1),...,f(j), namely its images at p*t.
                if popcount(anchors) < need[j]:
                    return None
                if j not in chosen:
                    continue
                xs = chosen[j]
                missing = len(bins[j]) - len(xs)
                if missing:
                    dom = anchors if not xs else anchors & (-1 << (xs[-1] + 1))
                    spare = popcount(dom) - missing
                    if spare < 0:
                        return None
                    if spare <= slack:
                        pick, domain, slack = j, dom, spare

            if not pick:
                return finish(left)
            shape = sum(1 << f[i] for i in range(1, pick + 1))
            after = [0, 0] + [need[j] - pick // j for j in range(2, max_m + 1)]
            for x in bits(domain):
                # Increasing anchors lose only permutations of identical blocks.
                if slack < 0:
                    break
                chosen[pick].append(x)
                answer = place(left ^ shift(shape, x), after)
                chosen[pick].pop()
                if answer is not None:
                    return answer
                slack -= 1
            return None

        return place(free, demand)

    # At most k keys, one per divisor. In a cyclic group multiplication
    # by a unit fixing all previous prime images preserves the subproblem.
    representatives = {}

    def reps(g):
        if len(moduli) != 1 or g == 1:
            return full
        if g not in representatives:
            units = [u for u in watched(range(1, k))
                     if gcd(u, k) == 1 and (u - 1) * g % k == 0]
            seen = mask = 0
            for x in watched(range(k)):
                if not (seen >> x) & 1:
                    mask |= 1 << x
                    for u in watched(units):
                        seen |= 1 << (u * x % k)
            representatives[g] = mask
        return representatives[g]

    def visit(i, used, g):
        tick()
        free = full ^ used
        if i == len(core):
            return pack(free)
        terms, levels, bounds = core[i]
        candidates = free
        for q, minimum in watched(bounds):
            candidates &= shift(free, neg[f[q]])
            if popcount(candidates) < minimum:
                return None
        shapes = [sum(1 << f[q] for q in level) for level in watched(levels)]
        for x in bits(candidates & reps(g)):
            occupied, multiple = used, 0
            for shape in watched(shapes):
                multiple = add[multiple][x]
                image = shift(shape, multiple)
                if occupied & image:
                    break
                occupied |= image
            else:
                for n, q in watched(terms):
                    f[n] = add[x][f[q]]
                answer = visit(i + 1, occupied, gcd(g, x))
                if answer is not None:
                    return answer
        return None

    return visit(0, 1, k)


def verify_map(k, moduli, f):
    if len(f) != k + 1 or set(f[1:]) != set(range(k)):
        raise ArithmeticError("candidate is not a bijection")
    v = [digits(x, moduli) for x in watched(f[1:])]
    for i in watched(range(1, k + 1)):
        for j in watched(range(1, k // i + 1)):
            if v[i * j - 1] != vector_sum(v[i - 1], v[j - 1], moduli):
                raise ArithmeticError("candidate violates a product equation")


def elementary_types(k):
    # Independent group enumeration: partition each prime-power exponent.
    factors = []
    n = k
    for p in watched(range(2, k + 1)):
        if n == 1:
            break
        e = 0
        while n % p == 0:
            tick()
            n //= p
            e += 1
        if e:
            factors.append((p, e))

    def parts(p, e, low):
        tick()
        if e == 0:
            yield ()
        for t in watched(range(low, e + 1)):
            for rest in parts(p, e - t, t):
                yield (p ** t,) + rest

    def combine(i, prefix):
        tick()
        if i == len(factors):
            yield prefix
        else:
            p, e = factors[i]
            for part in parts(p, e, 1):
                yield from combine(i + 1, prefix + part)

    yield from combine(0, ())


def direct_exists(k, moduli):
    # Independent negative verifier: assign function-table entries and enforce
    # the actual multiplication triples, without using prime-exponent formulas,
    # packing bounds, matchings, or the primary search's orbit representatives.
    equations = []
    for c in watched(range(2, k + 1)):
        for a in watched(range(2, isqrt(c) + 1)):
            if c % a == 0:
                equations.append((a, c // a, c))

    # Order the equations once. A newly known product is immediately available
    # to later equations because their right-hand indices are larger.
    known, stages = {1}, []
    for p in watched(range(2, k + 1)):
        if p in known or 2 * p > k:
            continue
        known.add(p)
        tests, pending = [], []
        for a, b, c in watched(equations):
            if a in known and b in known:
                tests.append((a, b, c, c not in known))
                known.add(c)
            else:
                pending.append((a, b, c))
        stages.append((p, tests))
        equations = pending
    if equations:
        raise ArithmeticError("verification schedule missed equations")

    elements = [digits(x, moduli) for x in watched(range(k))]
    plus = {a: {b: vector_sum(a, b, moduli) for b in elements}
            for a in watched(elements)}
    v = [None] * (k + 1)
    v[1] = elements[0]

    def solve(i, used):
        tick()
        if i == len(stages):
            # All nonidentity equations hold. Any unassigned indices occur
            # only in identity equations, so biject them to the unused values.
            return True
        p, tests = stages[i]
        for x in watched(elements):
            if x in used:
                continue
            # Coordinatewise unit scaling can normalize the very first image.
            if i == 0 and any(t and d % t for t, d in zip(x, moduli)):
                continue
            v[p] = x
            occupied = used | {x}
            for a, b, c, fresh in watched(tests):
                y = plus[v[a]][v[b]]
                if fresh:
                    if y in occupied:
                        break
                    occupied.add(y)
                    v[c] = y
                elif v[c] != y:
                    break
            else:
                if solve(i + 1, occupied):
                    return True
        return False

    return solve(0, {v[1]})


def run():
    positive = []
    detail = ""
    witness = None
    status = "none_found"
    note = "Every requested order admitted a directly verified bijection."
    try:
        # The supplied remark reports no checked interval; start at the
        # smallest positive order and leave the larger suggested case last.
        for k in watched((*range(1, 41), 195)):
            for i, moduli in enumerate(invariant_types(k)):
                detail = (f"k={k}: {i} complete invariant-factor types excluded, "
                          f"type {moduli} unfinished")
                f = search(k, moduli)
                if f is not None:
                    verify_map(k, moduli, f)
                    positive.append(k)
                    detail = ""
                    break
            else:
                count = 0
                detail = f"k={k}: primary exhaustion complete, re-verification unfinished"
                for moduli in elementary_types(k):
                    detail = (f"k={k}: primary exhaustion complete, {count} independent "
                              f"types excluded, elementary-divisor type {moduli} unfinished")
                    if direct_exists(k, moduli):
                        raise ArithmeticError("independent searches disagree")
                    count += 1
                detail = f"k={k}: nonexistence independently verified for all {count} types"
                witness = {"k": k}
                status = "counterexample"
                note = "Independent exhaustion of the defining equations ruled out every bijection."
                break
    except Cutoff:
        note = "The wall-time cutoff was reached without a verified counterexample."
    except Exception as exc:
        status = "error"
        note = f"The computation stopped with {type(exc).__name__}: {exc}."

    checked = "k with directly verified existence: " + (",".join(map(str, positive)) or "none")
    if detail:
        checked += "; " + detail
    return {"status": status, "checked": checked, "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
