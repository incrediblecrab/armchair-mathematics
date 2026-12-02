```python
from itertools import combinations_with_replacement
from collections import Counter
from multiprocessing import get_context
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

def cube(q, x, y, z):
    return {s % q for s in (x, y, z, x+y, x+z, y+z, x+y+z)}

def search():
    proved = {}
    witness8 = None
    for q in (2, 4, 8, 16, 32, 64):
        start = monotonic()
        triples = lambda: combinations_with_replacement(range(q), 3)
        edges = {sum(1 << r for r in cube(q, *t)) for t in triples()}
        minimal = []
        for e in edges:
            s = (e-1) & e
            while s and s not in edges:
                s = (s-1) & e
            if not s:
                minimal.append(e)
        clauses = [[-(r+1) for r in range(q) if e >> r & 1]
                   for e in sorted(minimal)]
        top = q

        # A previously proved upper bound also holds in the isomorphic subgroup.
        for h, bound in proved.items():
            enc = CardEnc.atmost([1+i*(q//h) for i in range(h)], bound,
                                 top_id=top, encoding=EncType.totalizer)
            clauses.extend(enc.clauses)
            top = max(top, enc.nv)

        # Redundant implications, not restrictions on the odd count:
        # if a,b,a+b are selected evens, each odd translate of {0,a,b,a+b}
        # misses an entry. For a=b, every step-a cycle avoids three in a row.
        h = q//2
        if q >= 16:
            from math import gcd
            with ITotalizer(lits=[1+r for r in range(1, q, 2)],
                            ubound=h-1, top_id=top) as ot:
                clauses.extend(ot.cnf.clauses)
                top = ot.top_id
                for a, b in combinations_with_replacement(range(2, q, 2), 2):
                    c = (a+b) % q
                    if not c:
                        continue
                    d = q // gcd(q, a)
                    cap = (h//d)*(2*d//3) if a == b else 3*h//4
                    clauses.append([-(1+r) for r in sorted({a,b,c})]
                                   + [-ot.rhs[cap]])

        def solve(k):
            # Bit-reversal groups congruence classes in the cardinality tree.
            width = q.bit_length()-1
            order = sorted(range(q), key=lambda r: f"{r:0{width}b}"[::-1])
            enc = CardEnc.equals([-(r+1) for r in order], q-k, top_id=top,
                                 encoding=EncType.totalizer)
            with Solver(name="cadical195", bootstrap_with=clauses+enc.clauses) as s:
                sat = s.solve()
                print("q", q, "k", k, "SAT" if sat else "UNSAT",
                      "conflicts", s.accum_stats()["conflicts"],
                      "seconds", round(monotonic()-start, 2), flush=True)
                if not sat:
                    return None
                model = set(s.get_model())
                A = {r for r in range(q) if 1+r in model}
            hits = sum(cube(q, *t) <= A for t in triples())
            print("A", sorted(A), "size", len(A), "odd", sum(r%2 for r in A),
                  "contained_generator_triples", hits, flush=True)
            assert len(A) == k and hits == 0
            return A

        print("q", q, "distinct_edges", len(edges), "minimal_by_size",
              sorted(Counter(e.bit_count() for e in minimal).items()), flush=True)
        k = 5*q//8
        if q == 8:
            witness8 = solve(k)
        if q == 64 and witness8 is not None:
            A = {r for r in range(q) if r % 8 in witness8}
            print("q64 lower bound: residues mod 8", sorted(witness8),
                  "size", len(A), "contained_generator_triples",
                  sum(cube(q, *t) <= A for t in triples()), flush=True)
        if solve(k+1) is not None:
            return
        proved[q] = k

if __name__ == "__main__":
    p = get_context("fork").Process(target=search)
    p.start()
    p.join(275)
    if p.is_alive():
        p.terminate()
        p.join()
        print("TIME LIMIT: unfinished modulus is UNKNOWN", flush=True)
    elif p.exitcode:
        print("Worker failed:", p.exitcode, flush=True)
```
