```python
from itertools import product
from functools import cache
from math import comb, prod
from collections import Counter
from fractions import Fraction
import sympy as sp

# Counts can be capped at four for rank: no matching uses five
# elements of one class. In a flat, type 4 denotes the full class.
slots = [{0, 1+i, 5+(i-1)%4, 5+i} for i in range(4)]
hall = []
for mask in range(16):
    I = [i for i in range(4) if mask >> i & 1]
    hall.append((len(set().union(*(slots[i] for i in I))),
                 tuple(i for i in range(4) if i not in I)))

@cache
def rank(c):
    return min(k + sum(c[i] for i in outside) for k, outside in hall)

types = [c for c in product(range(5), repeat=4)
         if all(c[i] == 4 or rank(c[:i]+(c[i]+1,)+c[i+1:]) > rank(c)
                for i in range(4))]
idx = {c:i for i,c in enumerate(types)}
ranks = [rank(c) for c in types]
assert ranks[-1] == 9
down = []
for t in types:
    row = []
    for u in product(*(range(v+1) for v in t)):
        if u == t or u not in idx:
            continue
        row.append((idx[u], rank(t)-rank(u), *(5*a+b for a,b in zip(t,u))))
    down.append(row)
print("Flat types by rank:", sorted(Counter(ranks).items()),
      "strict comparable type pairs:", sum(map(len, down)), flush=True)

@cache
def weights(m):
    actual = [0,1,2,3,m]
    return [comb(actual[t],actual[u]) if u <= t else 0
            for t,u in product(range(5),repeat=2)]

@cache
def gamma(sizes):
    A,B,C,D = map(weights,sizes)
    F = [[1]]
    for t in range(1,len(types)):
        r = ranks[t]
        grouped = [[0]*(r-d+1) for d in range(r+1)]
        for u,d,a,b,c,e in down[t]:
            w = A[a]*B[b]*C[c]*D[e]
            q = grouped[d]
            for k,v in enumerate(F[u]):
                q[k] += w*v
        f = [0]*(r+1)
        for d in range(1,r+1):
            sign = (-1)**(d+1)
            for k,v in enumerate(grouped[d]):
                h = sign*v
                for j in range(k,k+d+1):
                    f[j] += h
        F.append(f)
    # F is the bottom row of B^{-1}; multiply on the right by Z.
    H = F[-1][:]
    for d in range(1,10):
        for k,v in enumerate(grouped[d]):
            H[k+d] += (-1)**d*v
    assert H.pop() == 0 and H == H[::-1]
    G = []
    for j in range(5):
        h = H[j]
        G.append(h)
        for k in range(9-2*j):
            H[k+j] -= h*comb(8-2*j,k)
    assert not any(H)
    return tuple(G)

def sizes(p,m,n):
    return (m,n,4,4) if p == 'adj' else (m,4,n,4)

z = sp.Symbol('z')
@cache
def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)),z,domain=sp.QQ)
    S = P.sqf_part()
    seq = S.sturm()
    def variations(vals):
        v = [a > 0 for a in vals if a != 0]
        return sum(a != b for a,b in zip(v,v[1:]))
    return (P.degree(), S.degree(), variations([(-1)**q.degree()*q.LC() for q in seq]),
            variations([q.TC() for q in seq]), variations([q.LC() for q in seq]),
            P.TC() == 0)

grid = [4,5,8,16,64,256]
results = {}
for p in ('adj','opp'):
    tally = Counter()
    for m,n in product(grid,repeat=2):
        g = gamma(sizes(p,m,n))
        results[p,m,n] = g
        cert = sturm(g)
        tally[cert] += 1
        if cert[2]-cert[3] < cert[1] or cert[-1]:
            print("REPLAY NEEDED:",p,m,n,g,cert,flush=True)
    print(p,"(degree, square-free degree, V(-inf), V(0), V(+inf), zero root):",
          dict(tally))
    for m,n in [(4,4),(8,16),(256,256)]:
        print(p,m,n,results[p,m,n])
print("Placement differences on ordered grid:",
      Counter(tuple((a>b)-(a<b) for a,b in zip(results['opp',m,n],results['adj',m,n]))
              for m,n in product(grid,repeat=2)), flush=True)

# A chain's multiplicity has degree <=3 per varying class: at the
# unique partial-to-full step the factor is binom(size,k), k<=3.
# Thus 4x4 forward differences reconstruct each coefficient exactly.
basis = {}
for p in ('adj','opp'):
    data = {(a,b):gamma(sizes(p,4+a,4+b)) for a,b in product(range(4),repeat=2)}
    rows = {}
    for i,j in product(range(4),repeat=2):
        rows[i,j] = tuple(sum((-1)**(i+j-a-b)*comb(i,a)*comb(j,b)*data[a,b][k]
                              for a,b in product(range(i+1),range(j+1)))
                          for k in range(5))
    for m,n in product(grid,repeat=2):
        assert tuple(sum(comb(m-4,i)*comb(n-4,j)*v[k] for (i,j),v in rows.items())
                     for k in range(5)) == results[p,m,n]
    basis[p] = [v for v in rows.values() if any(v)]
    print(p,"zero Newton rows:",[ij for ij,v in rows.items() if not any(v)])

def eval_scaled(g,t):
    a,b = t.numerator,t.denominator
    return sum(c*(-a)**k*b**(4-k) for k,c in enumerate(g))

ts = sorted({Fraction(a,b) for a in range(1,33) for b in range(1,129)}
            | {Fraction(1,2**k) for k in range(8,15)})
def cost(t):
    return (t.numerator+t.denominator,t.denominator)
for label,rows in [*basis.items(),('both',basis['adj']+basis['opp'])]:
    neg,pos = [],[]
    for t in ts:
        vals = [eval_scaled(g,t) for g in rows]
        if max(vals)<0:
            neg.append(t)
        if min(vals)>0:
            pos.append(t)
    best = None
    for b in pos:
        left = [a for a in neg if a<b]
        right = [c for c in neg if c>b]
        if left and right:
            triple = (min(left,key=cost),b,min(right,key=cost))
            key = (sum(cost(t)[0] for t in triple),triple)
            if best is None or key<best:
                best = key
    if best:
        triple = best[1]
        print(label,"separators z:",tuple(str(-t) for t in triple),
              "minimum signed scaled evaluations at 0, separators, leading:",
              [min(g[0] for g in rows)]
              + [min(s*eval_scaled(g,t) for g in rows)
                 for s,t in zip((-1,1,-1),triple)]
              + [min(g[4] for g in rows)],flush=True)
    else:
        print(label,"no strict common separator triple on search grid",flush=True)
```
