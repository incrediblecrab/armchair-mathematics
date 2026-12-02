```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def cube(n, x, y, z):
    return tuple(sorted({x, y, z, (x+y)%n, (x+z)%n, (y+z)%n, (x+y+z)%n}))

def contained(n, A):
    # Unordered generator triples, with repetition. The bit intersections
    # require all four translates of z, not just the three pair sums.
    b = sum(1 << x for x in A)
    mask = (1 << n) - 1
    shift = [((b >> x) | (b << (n-x))) & mask for x in range(n)]
    for x in sorted(A):
        for y in sorted(A):
            if y < x or (x+y)%n not in A:
                continue
            zs = b & shift[x] & shift[y] & shift[(x+y)%n] & (-1 << y)
            while zs:
                bit = zs & -zs
                yield cube(n, x, y, bit.bit_length()-1)
                zs -= bit

@lru_cache(None)
def upper(n):
    if n == 1:
        return 0
    # Proposition 2: above 5n/8 there are strictly fewer than n/3 odds.
    return max(5*n//8, (n-1)//3 + upper(n//2))

base = next(set(s) for s in combinations(range(1,8), 5)
            if next(contained(8, set(s)), None) is None)
print("Threshold control: residues mod 8", sorted(base), flush=True)

def search(q, m, seconds):
    n = q*m
    k = 5*n//8 + 1
    osizes = list(range(k-upper(n//2), (n-1)//3+1))
    control = {i for i in range(n) if i%8 in base}
    print("q M N target odd_cases control_size control_cubes:",
          q, m, n, k, osizes, len(control), sum(1 for _ in contained(n,control)),
          flush=True)
    if not osizes:
        return
    pool = IDPool(start_from=n+1)
    cnf = [[-1]]  # 0 itself gives B_3(0,0,0).
    for r in range(q):
        d = 3 if r%2 else 1
        order = [1+r+q*((pow(d,-1,m)*j)%m) for j in range(m)]
        starts = [pool.id() for _ in order]
        for j, v in enumerate(order):
            cnf.append([order[j-1], -v, starts[j]])
        cnf.extend(CardEnc.atmost(starts, 1, vpool=pool,
                                  encoding=EncType.seqcounter).clauses)
    # First impose all repeated-generator cubes; add general cubes on demand.
    rep = {cube(n,x,x,z) for x in range(1,n) for z in range(1,n)}
    cnf.extend([-(a+1) for a in e] for e in rep if 0 not in e)
    for o in osizes:
        extra = []
        for parity, count in [(1,o), (0,k-o)]:
            vs = [i+1 for i in range(parity,n,2)]
            extra.extend(CardEnc.equals(vs,count,vpool=pool,
                                        encoding=EncType.totalizer).clauses)
        learned = rounds = 0
        start = monotonic()
        status = "UNKNOWN"
        with Minisat22(bootstrap_with=cnf+extra) as s:
            timer = Timer(seconds, s.interrupt)
            timer.daemon = True
            timer.start()
            try:
                while monotonic()-start < seconds:
                    ans = s.solve_limited(expect_interrupt=True)
                    if ans is not True:
                        status = "UNSAT" if ans is False else "UNKNOWN"
                        break
                    rounds += 1
                    A = {v-1 for v in s.get_model() if 1 <= v <= n}
                    bad = set(contained(n,A))
                    if not bad:
                        assert len(A)==k and sum(i%2 for i in A)==o
                        cert = []
                        for r in range(q):
                            d = 3 if r%2 else 1
                            J = {d*t%m for t in range(m) if r+q*t in A}
                            a = next((j for j in J if (j-1)%m not in J),0)
                            assert J == {(a+j)%m for j in range(len(J))}
                            cert.append((d,a,len(J)))
                        print("COUNTEREXAMPLE", n, sorted(A),
                              "(d,a,L) by residue", cert, "cube count",len(bad),
                              flush=True)
                        status = "SAT"
                        break
                    for e in bad:
                        s.add_clause([-(a+1) for a in e])
                    learned += len(bad)
            finally:
                timer.cancel()
                timer.join()
        print(" odd",o,status,"candidate_models",rounds,"added_cube_clauses",
              learned,"seconds",round(monotonic()-start,2),flush=True)
        if status=="SAT":
            return

for q,m,seconds in [(8,4,5),(8,8,15),(16,4,15),(8,16,24),(16,8,24)]:
    search(q,m,seconds)
```
