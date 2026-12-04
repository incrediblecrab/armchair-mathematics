```python
from itertools import combinations
from functools import cmp_to_key
from time import monotonic
from pysat.solvers import Solver

def blue(a, b):
    return (a-b) % 8 in (0, 1, 2, 6, 7)

def longest(w):
    n = len(w)
    L = [[1]*n for _ in w]
    R = [[1]*n for _ in w]
    for i in reversed(range(n)):
        for j in range(i+1, n):
            e = blue(w[i], w[j])
            L[i][j] = max(L[i][j-1], 1+R[i+1][j] if e else 1)
            R[i][j] = max(R[i+1][j], 1+L[i][j-1] if e else 1)
    i = max(range(n), key=lambda x: L[x][-1])
    j, left, p = n-1, True, []
    while i <= j:
        if left:
            p.append(i)
            if L[i][j] == 1: break
            while not (blue(w[i], w[j]) and L[i][j] == 1+R[i+1][j]):
                j -= 1
            i += 1
        else:
            p.append(j)
            if R[i][j] == 1: break
            while not (blue(w[i], w[j]) and R[i][j] == 1+L[i][j-1]):
                i += 1
            j -= 1
        left = not left
    return p

def run(t, seconds):
    start = monotonic()
    q = 2*t+1
    w = [a for a in range(8) for _ in range(1 if a in (2,5,7) else t)]
    n = len(w)
    ids = [[i for i in range(n) if w[i] == a] for a in range(8)]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    with Solver(name='cadical195') as sat:
        sat.add_clause([1])
        def clause(*xs):
            if 1 not in xs:
                sat.add_clause([x for x in xs if x != -1])
        lt = [[-1]*n for _ in w]
        for i,j in combinations(range(n), 2):
            u = 1 if w[i] == w[j] else var()
            lt[i][j], lt[j][i] = u, -u
        for i,j,k in combinations(range(n), 3):
            clause(-lt[i][j], -lt[j][k], lt[i][k])
            clause(lt[i][j], lt[j][k], -lt[i][k])
        # a -> 4-a fixes the multiset and swaps 5 and 7.
        clause(lt[ids[5][0]][ids[7][0]])

        def ge(A,k):
            return 1 if k <= 0 else A[k-1] if k <= len(A) else -1
        def merge(A,B):
            C = [var() for _ in range(len(A)+len(B))]
            for i in range(len(A)+1):
                for j in range(len(B)+1):
                    if i+j:
                        clause(-ge(A,i), -ge(B,j), ge(C,i+j))
                    if i+j < len(C):
                        clause(ge(A,i+1), ge(B,j+1), -ge(C,i+j+1))
            return C

        # Block a whole class of paths at once: C is a saturated clique.
        # On S=C+x (even size q+1), the sorted ranks of the endpoints
        # of an AP edge sum to q+2 or q+3. Only x can meet a red edge.
        for a in range(8):
            types = [a, (a+1)%8, (a+2)%8]
            C = [y for b in types for y in ids[b]]
            if len(C) != q: continue
            rank = []
            for v in range(n):
                groups = [[lt[y][v] for y in ids[b] if y != v] for b in types]
                groups.sort(key=len)
                rank.append(merge(merge(groups[0],groups[1]), groups[2]))
            for x in set(range(n))-set(C):
                witness = []
                for y in C:
                    if blue(w[x], w[y]): continue
                    u = var()
                    witness.append(u)
                    # f(v) counts C strictly before v. Require
                    # q <= f(x)+f(y)+[x<y] <= q+1 if u is chosen.
                    for z in (0,1):
                        guard = -lt[x][y] if z else lt[x][y]
                        for r in range(q+1):
                            clause(-u, guard, ge(rank[x],r+1), ge(rank[y],q-z-r))
                            clause(-u, guard, -ge(rank[x],r), -ge(rank[y],q+2-z-r))
                clause(*witness)

        models = blocks = 0
        while monotonic()-start < seconds:
            sat.conf_budget(3000)
            res = sat.solve_limited()
            if res is None: continue
            if not res:
                print(t, "UNSAT", "models",models,"extra path blocks",blocks,
                      "conflicts",sat.accum_stats()['conflicts'],flush=True)
                return
            models += 1
            pos = set(v for v in sat.get_model() if v>0)
            def val(u): return u in pos if u>0 else -u not in pos
            order = sorted(range(n), key=cmp_to_key(lambda x,y: -1 if val(lt[x][y]) else 1))
            word = [w[x] for x in order]
            p = longest(word)
            if len(p) <= q:
                from functools import cache
                @cache
                def score(i,j,side):
                    if side == 0:
                        return max([1]+[1+score(i+1,h,1) for h in range(i+1,j+1)
                                         if blue(word[i],word[h])])
                    return max([1]+[1+score(h,j-1,0) for h in range(i,j)
                                     if blue(word[h],word[j])])
                exact = max(score(i,n-1,0) for i in range(n))
                red = sum(not any(blue(word[i],word[j]) for i,j in combinations(T,2))
                          for T in combinations(range(n),3))
                assert exact == len(p) == q and red == 0
                print("SURVIVOR",t,''.join(map(str,word)),"maximum",exact,
                      "red triangles",red,flush=True)
                return True
            # Every contiguous even-length segment starting at an even
            # (zero-based) traversal index is another left-start AP.
            for s in range(0,len(p)-q,2):
                v = [order[i] for i in sorted(p[s:s+q+1])]
                clause(*(-lt[x][y] for x,y in zip(v,v[1:])))
                blocks += 1
        print(t,"OPEN at budget","models",models,"extra path blocks",blocks,
              "conflicts",sat.accum_stats()['conflicts'],flush=True)

for t, budget in [(2,25),(3,35),(4,35),(5,35),(6,75),(7,45)]:
    if run(t,budget): break
```
