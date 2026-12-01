```python
import time

START = time.monotonic()
SEARCH_END = START + 872
VERIFY_END = START + 892

import json
from functools import lru_cache
from math import comb

pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class Deadline(Exception):
    pass


def check(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


def bound(n, t):
    best = t * comb(n, n // 2 + 1)
    prefix = 0
    for k in range(n - 1):  # k = h - 1
        check()
        c = comb(n - 1, k)
        prefix += c
        best = max(best, (1 << (n - 1)) - prefix + (t - 1) * c)
    return best


class Search:
    # Bit X in row i is the membership variable for subset mask X in family i.
    # Strict reading: rows can be empty or identical; only proper inclusion
    # conflicts across rows, and complementation conflicts only within a row.
    def __init__(self, n, t):
        self.n, self.t = n, t
        self.H = bound(n, t)
        self.N = 1 << n
        full = (1 << self.N) - 1
        self.swaps = []
        self.ranks = [1] + [0] * n
        for j in range(n):
            check()
            s = 1 << j
            self.swaps.append((s, full // ((1 << s) + 1)))
            for k in range(j + 1, 0, -1):
                self.ranks[k] |= self.ranks[k - 1] << s
        self.high = full ^ self.swaps[-1][1]

        # DFS stores one deferred sibling per depth, not a catalogue of
        # assignments. Each domain row occupies at most 256 bits.
        self.stack = [((full,) * t, (0,) * t, (self.N - 1,))]
        self.nodes = 0
        self.started = self.exhausted = False

    @lru_cache(maxsize=128)
    def reflect(self, a):
        # Send bit X to bit ([n] \ X) by flipping each index coordinate.
        for s, low in self.swaps:
            a = ((a & low) << s) | ((a >> s) & low)
        return a

    @lru_cache(maxsize=128)
    def shadow(self, a):
        # Union of the STRICT lower and upper shadows of the members of a.
        # Keep the two closures separate, and record only actual moves.
        down = up = a
        strict = 0
        for s, low in self.swaps:
            lower = (down >> s) & low
            higher = (up & low) << s
            strict |= lower | higher
            down |= lower
            up |= higher
        return strict

    def pack(self, a):
        # Choose one available member of every represented complement pair.
        return a & ~(self.high & self.reflect(a))

    def orbit(self, x, blocks):
        # Coordinates within each block are interchangeable in all live rows.
        mixed = [(b, pop(x & b)) for b in blocks if 0 < (x & b) < b]
        varying = sum(b for b, _ in mixed)  # disjoint coordinate masks
        fixed = x & ~varying
        result = 0
        u = varying
        while True:
            check()
            if all(pop(u & b) == k for b, k in mixed):
                result |= 1 << (fixed | u)
            if not u:
                return result
            u = (u - 1) & varying

    def step(self, known):
        live, picked, blocks = self.stack.pop()
        target = self.H + 1
        rev = tuple(self.reflect(a) for a in live)
        cap = [pop(a | b) // 2 for a, b in zip(live, rev)]
        sizes = [pop(a) for a in picked]
        used = sum(sizes)
        if used + sum(cap) < target:
            return None

        # A certified bound B for s rows applies to EVERY s-subtuple.
        # Summing over those subtuples bounds any k >= s rows by floor(kB/s).
        limits = sorted(a + b for a, b in zip(sizes, cap))
        for s in range(2, self.t):
            B = known.get((self.n, s))
            if B is not None:
                for k in range(s, self.t + 1):
                    if k * B // s + sum(limits[:self.t - k]) < target:
                        return None

        i = cap.index(max(cap))
        if used + cap[i] >= target:
            return tuple(p | self.pack(live[i]) if j == i else p
                         for j, p in enumerate(picked))

        # A live option with no cross-row conflict can replace its complement
        # in any completion, or be added if neither was used. Do this in bulk.
        shadows = tuple(self.shadow(a) for a in live)
        safe = []
        for i, a in enumerate(live):
            check()
            blocked = 0
            for j, sh in enumerate(shadows):
                if j != i:
                    blocked |= sh
            safe.append(self.pack(a & ~blocked))
        if any(safe):
            self.stack.append((
                tuple(a & ~(p | self.reflect(p)) for a, p in zip(live, safe)),
                tuple(a | p for a, p in zip(picked, safe)),
                blocks,
            ))
            return None

        # Rank sampling is ONLY a pivot heuristic. Both outcomes of the
        # resulting orbit branch are searched; no rank is ruled out by score.
        single = tuple(a & ~b for a, b in zip(live, rev))
        best = None
        for i, a in enumerate(live):
            if a in live[:i]:
                continue
            for layer in self.ranks:
                check()
                m = a & layer
                if not m:
                    continue
                bit = m & -m
                sh = self.shadow(bit)
                lost = sum(pop(sh & single[j]) for j in range(self.t) if j != i)
                degree = sum(pop(sh & live[j]) for j in range(self.t) if j != i)
                if best is None or (lost, degree) > best:
                    best = (lost, degree)
                    row, x, conflicts = i, bit.bit_length() - 1, sh
        if best is None:
            raise RuntimeError("nonterminal node has no live pivot")

        # Either nothing in this orbit is used, or a residual solution can
        # be permuted to use (row,x). Only the live domains need be invariant:
        # they already exclude every conflict with the fixed picks.
        orbit = self.orbit(x, blocks)
        if live == rev:
            orbit |= self.reflect(orbit)
        without = tuple(a & ~orbit if a == live[row] else a for a in live)
        self.stack.append((without, picked, blocks))

        bit = 1 << x
        pair = bit | (1 << (self.N - 1 - x))
        with_x = tuple(a & ~(pair if j == row else conflicts)
                       for j, a in enumerate(live))
        picks = tuple(p | bit if j == row else p for j, p in enumerate(picked))
        refined = tuple(z for b in blocks for z in (b & x, b & ~x) if z)
        self.stack.append((with_x, picks, refined))
        return None

    def advance(self, known, until):
        while self.stack and time.monotonic() < until:
            check()
            self.started = True
            answer = self.step(known)
            self.nodes += 1
            if answer is not None:
                return answer
        if not self.stack:
            self.exhausted = True
            known[self.n, self.t] = self.H
        return None


def search(jobs):
    known = {}
    # Start cheaply, but reserve time for every eligible pair before spending
    # the remaining budget on the cheapest unfinished one. Never restart DFS.
    for i, job in enumerate(jobs):
        check()
        now = time.monotonic()
        until = now + (SEARCH_END - now) / (len(jobs) - i + 1)
        answer = job.advance(known, until)
        if answer is not None:
            return job, answer
    for job in jobs:
        check()
        if not job.exhausted:
            answer = job.advance(known, SEARCH_END)
            if answer is not None:
                return job, answer
    return None


def decode(job, rows):
    families = []
    for row in rows:
        check(VERIFY_END)
        family = []
        while row:
            check(VERIFY_END)
            bit = row & -row
            x = bit.bit_length() - 1
            family.append([j + 1 for j in range(job.n) if x & (1 << j)])
            row ^= bit
        families.append(family)
    return {"n": job.n, "t": job.t, "families": families,
            "total": sum(map(len, families)), "H": job.H}


def verify(w):
    # Independent verifier on the actual output representation, using ordinary
    # sets, literal strict subset tests, and a fresh evaluation of the formula.
    n, t, families = w["n"], w["t"], w["families"]
    if type(n) is not int or type(t) is not int or not (2 <= n <= 8 and t >= 2):
        raise ValueError("invalid parameters")
    middle = t * comb(n, n // 2 + 1)
    if middle >= 2**n - 2 or len(families) != t:
        raise ValueError("wrong search range or number of families")
    H = middle
    for h in range(1, n):
        check(VERIFY_END)
        H = max(H, 2**(n - 1) - sum(comb(n - 1, k) for k in range(h))
                + (t - 1) * comb(n - 1, h - 1))

    universe = frozenset(range(1, n + 1))
    earlier = []
    total = 0
    for family in families:
        check(VERIFY_END)
        current = set()
        for elements in family:
            check(VERIFY_END)
            if any(type(e) is not int or e not in universe for e in elements):
                raise ValueError("element outside the ground set")
            x = frozenset(elements)
            if len(x) != len(elements) or x in current:
                raise ValueError("duplicate element or duplicate member")
            if universe - x in current:
                raise ValueError("complements in one family")
            for other in earlier:
                check(VERIFY_END)
                for y in other:
                    check(VERIFY_END)
                    if x < y or y < x:
                        raise ValueError("proper inclusion across families")
            current.add(x)
        total += len(current)
        earlier.append(current)
    if w["H"] != H or w["total"] != total or total <= H:
        raise ValueError("reported totals do not establish a strict violation")


def main():
    jobs = []
    witness = winner = None
    status = "none_found"
    note = "No counterexample was found before the search cutoff."
    verifying = False
    try:
        for n in range(2, 9):
            check()
            last = (2**n - 3) // comb(n, n // 2 + 1)
            for t in range(2, last + 1):
                check()
                jobs.append(Search(n, t))
        jobs.sort(key=lambda j: (j.t * j.N, j.n, j.t))
        result = search(jobs)
        if result is not None:
            verifying = True
            job, rows = result
            candidate = decode(job, rows)
            verify(candidate)
            winner, witness = job, candidate
            status = "counterexample"
            note = "The explicit families passed independent definition-level verification."
        elif all(j.exhausted for j in jobs):
            note = "Every eligible pair through n=8 was exhaustively excluded."
    except Deadline:
        if verifying:
            status = "error"
            note = "A candidate could not be verified before the verification cutoff."
    except Exception as exc:
        status = "error"
        note = f"Computation failed with {type(exc).__name__}: {exc}."

    coverage = []
    for j in jobs:
        if j is winner:
            state = "verified witness"
        elif j.exhausted:
            state = "excluded"
        elif j.started:
            state = f"inconclusive ({j.nodes} completed DFS nodes)"
        else:
            state = "not started"
        coverage.append(f"({j.n},{j.t}) {state}")
    checked = ("2<=n<=8, t>=2, t*C(n,floor(n/2)+1)<2^n-2; (n,t): "
               + "; ".join(coverage))
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
