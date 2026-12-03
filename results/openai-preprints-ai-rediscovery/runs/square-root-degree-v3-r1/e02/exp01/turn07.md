```python
from fractions import Fraction as F
from functools import lru_cache, reduce
from collections import Counter
import math
import numpy as np
from scipy.optimize import linprog

# Cover weight space by simplicial cones, bounding the whole objective
# on each cone, not optimizing each prefix independently. All successful
# cone tests use exact rational dual witnesses.
n = 6
N = 1 << (n-1)
sing = tuple(1 << i for i in range(n))
odd = [s for s in range(1 << n) if s.bit_count() % 2]
H = {s: [(-1)**((s & x).bit_count()) for x in range(N)] for s in odd}

def cheaper(s,t):
    return all((s % (1<<j)).bit_count() <= (t % (1<<j)).bit_count()
               for j in range(1,n+1))

U = sorted(set(odd)-set(sing),key=lambda s:sum(n-i for i in range(n) if s>>i&1))
fam = [0]
for j,t in enumerate(U):
    pred = sum(1<<i for i,s in enumerate(U[:j]) if cheaper(s,t))
    fam += [v|(1<<j) for v in fam if v&pred == pred]

# In the only nontrivial case the full Walsh coefficient vanishes, so
# the negative truth-table count is even. Each numerator of a singleton
# coefficient is then divisible by 4. After flips and the zero-singleton
# reduction, a_i >= 1/16. The odd part need not itself be Boolean.
floor = F(1,16)
def rat(z):
    return F(float(z)).limit_denominator(100000)

def investigate(D,limit=450):
    miss = sorted(set(odd)-set(D))
    eq = np.array([H[s] for s in miss],dtype=int).reshape(-1,N)
    B = np.array([H[s] for s in sing],dtype=int)
    # Right-shift dominated masks never increase max cost on sorted rays,
    # including the bilinear cost of two different sorted rays.
    mx = [s for s in D if not any(t!=s and cheaper(s,t) for t in D)]
    idx = [[i for i in range(n) if s>>i&1] for s in mx]
    @lru_cache(None)
    def bound(u):
        L = np.asarray(u) @ B
        res = linprog(-L,A_eq=eq,b_eq=np.zeros(len(miss)),
                      A_ub=-B,b_ub=np.full(n,-float(N*floor)),
                      bounds=(-1,1),method='highs')
        assert res.success
        dual = [(rat(z),H[s]) for z,s in zip(res.eqlin.marginals,miss) if abs(z)>1e-10]
        tau = [max(F(0),-rat(z)) for z in res.ineqlin.marginals]
        dual += [(z,H[s]) for z,s in zip(tau,sing) if z]
        upper = sum(abs(int(L[x])+sum(z*h[x] for z,h in dual))
                    for x in range(N))/N - floor*sum(tau)
        assert abs(float(upper)+res.fun/N) < 1e-7*max(u)
        return upper
    @lru_cache(None)
    def pair(u,v):
        h = bound(u)*bound(v)
        return tuple(F(sum(u[i]*v[i] for i in I))-h for I in idx)
    def mid(u,v):
        w = [a*v[0]+b*u[0] for a,b in zip(u,v)]
        g = reduce(math.gcd,w)
        return tuple(x//g for x in w)
    rays = tuple(tuple(int(i<=j) for i in range(n)) for j in range(n))
    stack = [rays]
    done = 0
    while stack and done < limit:
        V = stack.pop()
        done += 1
        for u in V:
            if max(pair(u,u)) < 0:
                return "relaxed hit",done,(u,bound(u),max(sum(u[i]**2 for i in I) for I in idx))
        pairs = [(i,j) for i in range(n) for j in range(i,n)]
        A = [pair(V[i],V[j]) for i,j in pairs]
        if any(all(row[k]>=0 for row in A) for k in range(len(mx))):
            continue
        # A common support distribution with all mixed Gram inequalities
        # nonnegative proves the claim on every nonnegative combination.
        M = np.array([[float(a)/(V[i][0]*V[j][0]) for a in row]
                      for (i,j),row in zip(pairs,A)])
        lp = linprog([0]*len(mx)+[-1],A_ub=np.column_stack((-M,np.ones(len(A)))),
                     b_ub=np.zeros(len(A)),A_eq=[[1]*len(mx)+[0]],b_eq=[1],
                     bounds=[(0,None)]*len(mx)+[(None,None)],method='highs')
        assert lp.success
        p = [max(F(0),rat(x)) for x in lp.x[:-1]]
        if sum(p)>0 and all(sum(x*y for x,y in zip(p,row))>=0 for row in A):
            continue
        i,j = max(((i,j) for i,j in pairs if i<j),
                  key=lambda ij:sum((V[ij[0]][k]/V[ij[0]][0] -
                                     V[ij[1]][k]/V[ij[1]][0])**2 for k in range(n)))
        w = mid(V[i],V[j])
        for a in (i,j):
            T = list(V)
            T[a] = w
            stack.append(tuple(T))
    return ("budget" if stack else "certified"),done,None

stats = Counter()
examples = {}
for v in fam:
    D = sing+tuple(t for j,t in enumerate(U) if v>>j&1)
    status,k,data = investigate(D)
    stats[status] += 1
    stats["cells"] += k
    if status!="certified":
        examples.setdefault(status,[])
        if len(examples[status])<12:
            examples[status].append((tuple(s for s in D if not any(
                t!=s and cheaper(s,t) for t in D)),data))
print("six-bit sorted odd ideals",len(fam),dict(stats),examples)
```
