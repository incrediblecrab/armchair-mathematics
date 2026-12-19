```python
from collections import Counter, defaultdict
from itertools import combinations

N = 12
test = [(0,2),(2,6),(3,5),(3,6),(6,8),(6,9),(6,10),(6,11),(0,6)]
comparison = [(0,5),(1,4),(5,7),(7,9),(0,4),(0,7),(0,9),(0,10),(1,3)]
factors = [(0,5)]*14 + [(1,4)] + [(5,7)]*2 + [(7,9)]
boundary = {(i,i+1) for i in range(N-1)} | {(0,N-1)}
zero = (0,)*(N-3)

def crosses(x, y):
    a,b = x
    c,d = y
    return a < c < b < d or c < a < d < b

def mul(P, Q):
    R = Counter()
    for u, m in P.items():
        for v, n in Q.items():
            R[tuple(i+j for i,j in zip(u,v))] += m*n
    return R

def expand(seed):
    assert len(set(seed)) == N-3 and not (set(seed) & boundary)
    assert all(0 <= i < j < N for i,j in seed)
    assert not any(crosses(x,y) for x,y in combinations(seed,2))
    one = Counter({zero: 1})
    p = {edge: one for edge in boundary}
    index = {x:i for i,x in enumerate(seed)}
    for x,i in index.items():
        p[x] = Counter({tuple(int(k == i) for k in range(N-3)): 1})

    # Solve Ptolemy only when all four sides are known and the
    # divisor is an original seed variable (an exact exponent shift).
    while not all(x in p for x in factors):
        before = len(p)
        for a,b,c,d in combinations(range(N),4):
            sides = [(a,b),(c,d),(a,d),(b,c)]
            if not all(x in p for x in sides):
                continue
            u,v = (a,c),(b,d)
            for x,y in [(u,v),(v,u)]:
                if x not in index or y in p:
                    continue
                A,B,C,D = (p[e] for e in sides)
                num = mul(A,B) + mul(C,D)
                i = index[x]
                p[y] = Counter({z[:i]+(z[i]-1,)+z[i+1:]: n
                                for z,n in num.items()})
        assert len(p) > before, "Ptolemy reconstruction stalled"
    M = one
    for x in factors:
        M = mul(M,p[x])
    return M

M = expand(test)
print("Comparison expansion:", dict(expand(comparison)))

def fixed(z,j):
    return z[:j] + z[j+1:]

row = {u[3]: n for u,n in M.items()
       if fixed(u,3) == (7,-8,6,-1,0,-1,-1,6)}
print("Full d-slice (all nine variables retained):", sorted(row.items()))
print("Log-concavity difference at -7:",
      row.get(-7,0)**2 - row.get(-8,0)*row.get(-6,0))

def unimodality_failure():
    for j in range(len(test)):
        rows = defaultdict(dict)
        for u,n in M.items():
            rows[fixed(u,j)][u[j]] = n
        for key,r in rows.items():
            qs = sorted(r)
            peak = max(qs,key=r.get)
            if (len(qs) != qs[-1]-qs[0]+1 or
                any(r[q] > r[q+1] for q in range(qs[0],peak)) or
                any(r[q] < r[q+1] for q in range(peak,qs[-1]))):
                return j,key,sorted(r.items())
    return None

print("Nonunimodal test slice (zero-based direction), if any:", unimodality_failure())
```
