```python
from itertools import combinations, permutations
from functools import cache
from collections import defaultdict
from math import comb, factorial, gcd, prod
import sympy as sp

# A monomial is a five-tuple of column exponents, each packed in base 8.
zero = (0,) * 5

def parity(w):
    return (-1) ** sum(a > b for i, a in enumerate(w) for b in w[i+1:])

@cache
def hook(w):
    # Normalized first-four alternation, modulo the full alternant.
    a, z = w[:4], w[4]
    if len(set(a)) < 4:
        return ()
    s, a = parity(a), tuple(sorted(a))
    if z <= a[-1]:
        return ((a + (z,), s),)
    g = a + (z,)
    return tuple((g[:i] + g[i+1:] + (g[i],), s * (-1)**(i+1))
                 for i in range(4))

def partitions(n, top):
    if not n:
        yield ()
    for i in range(min(n, top), 0, -1):
        for rest in partitions(n-i, i):
            yield (i,) + rest

@cache
def flag_minor(c):
    terms = []
    for p in permutations(c):
        w = [0]*5
        for i, j in enumerate(p):
            w[j] = 8**i
        terms.append((tuple(w), parity(p)))
    return terms

def tableaux(lam):
    # Products of flag minors span the row-GL highest-weight space.
    heights = [sum(t > j for t in lam) for j in range(lam[0])]
    def visit(T, poly):
        if len(T) == len(heights):
            v = defaultdict(int)
            for w, x in poly.items():
                for k, s in hook(w):
                    v[k] += s*x
            yield T, {k:x for k,x in v.items() if x}
            return
        for c in combinations(range(5), heights[len(T)]):
            if T and any(a > b for a,b in zip(T[-1], c)):
                continue
            out = defaultdict(int)
            for w,x in poly.items():
                for u,s in flag_minor(c):
                    out[tuple(a+b for a,b in zip(w,u))] += s*x
            yield from visit(T+(c,), {k:x for k,x in out.items() if x})
    yield from visit((), {zero:1})

def primitive(v):
    g = 0
    for x in v.values():
        g = gcd(g,x)
        if g == 1:
            break
    return {k:x//g for k,x in v.items()} if g > 1 else v

def insert(v, basis, p=0):
    v = ({k:x%p for k,x in v.items() if x%p} if p else
         {k:x for k,x in v.items() if x})
    while v:
        k = min(v)
        if k not in basis:
            basis[k] = primitive(v) if not p else v
            return k
        u = basis[k]
        a,b = u[k],v[k]
        if p:
            b = b * pow(a,-1,p) % p
            w = v.copy()
            for j,x in u.items():
                w[j] = (w.get(j,0)-b*x) % p
            v = {j:x for j,x in w.items() if x}
        else:
            g = gcd(a,b)
            a,b = a//g,b//g
            w = {j:a*x for j,x in v.items()}
            for j,x in u.items():
                w[j] = w.get(j,0)-b*x
            v = primitive({j:x for j,x in w.items() if x})
    return None

@cache
def deletions(u):
    digs = []
    while u:
        digs.append(u%8)
        u //= 8
    ans = [(0,sum(digs),1)]
    for i,a in enumerate(digs):
        ans = [(d+k*8**i, b-k, f*factorial(a)//factorial(a-k))
               for d,b,f in ans for k in range(a+1)]
    return [t for t in ans if t[0]]

def pencil(lam):
    independent, names, cols = {}, [], []
    for T,v in tableaux(lam):
        if insert(v,independent) is not None:
            cols.append(v)
            names.append(T)
    h = len(cols)
    rows = defaultdict(dict)
    for i,v in enumerate(cols):
        for w,x in v.items():
            for j,u in enumerate(w):
                for d,b,f in deletions(u):
                    t = w[:j]+(u-d,)+w[j+1:]
                    for k,s in hook(t):
                        row = rows[d,k]
                        y = s*f*x
                        row[i] = row.get(i,0)+y
                        row[i+h] = row.get(i+h,0)+y*b
    # Retain original rows independent over Q in [A | B].
    # This preserves the row span under every specialization of A+qB.
    basis, keys, kept = {}, [], []
    for k,row in sorted(rows.items()):
        if insert(row,basis) is not None:
            keys.append(k)
            kept.append(row)
    return names, keys, kept

def specialize(rows,h,q):
    ans = []
    for row in rows:
        v = {}
        for j,x in row.items():
            i = j%h
            v[i] = v.get(i,0) + (x if j<h else q*x)
        ans.append(v)
    return ans

def pivots(rows,p=0):
    basis, ri, ci = {}, [], []
    for i,v in enumerate(rows):
        j = insert(v,basis,p)
        if j is not None:
            ri.append(i)
            ci.append(j)
    return ri,ci

def row_weights(lam):
    d = sum(lam)
    cells = [(i,j) for i,a in enumerate(lam) for j in range(a)]
    f = factorial(d)//prod(lam[i]-j+sum(t>j for t in lam[i+1:])
                           for i,j in cells)
    char = f*sum(j-i for i,j in cells)//comb(d,2)
    return f,(f-char)//2

@cache
def expected(lam):
    # Independent character check: <sign*(fixed boxes - 1), Schur_lam(C^5)>.
    d = sum(lam)
    ans = 0
    for cyc in partitions(5,5):
        h = [1]+[0]*d
        for k in cyc:
            for j in range(k,d+1):
                h[j] += h[j-k]
        def H(k):
            return h[k] if 0 <= k <= d else 0
        s = int(sp.Matrix(len(lam),len(lam),
                          lambda i,j:H(lam[i]-i+j)).det())
        z = prod(k**cyc.count(k)*factorial(cyc.count(k)) for k in set(cyc))
        ans += (120//z)*(-1)**(5-len(cyc))*(cyc.count(1)-1)*s
    assert ans%120 == 0
    return ans//120

for d in (6,7):
    total_h = total_r = 0
    jump = False
    for lam in partitions(d,d):
        f,minus = row_weights(lam)
        mult = f if d==6 else minus
        if not mult or len(lam)>5:
            continue
        names,keys,rows = pencil(lam)
        h = len(names)
        assert h == expected(lam), (lam,h,expected(lam))
        if not h:
            continue
        r = len(pivots(specialize(rows,h,0))[0])
        total_h += mult*h
        total_r += mult*r
        # All (r+1)-minors have degree <= r+1.
        end = 2 if min(h,len(rows))==r else r+1
        ranks = [r]
        for q in range(1,end+1):
            M = specialize(rows,h,q)
            actual = len(pivots(M)[0])
            ranks.append(actual)
            if actual > r:
                jump = True
                I,J = pivots(M,101)
                if len(I) <= r:
                    I,J = pivots(M)
                I,J = I[:r+1],J[:r+1]
                det = int(sp.Matrix([[M[i].get(j,0) for j in J] for i in I]).det())
                assert det
                print("JUMP: d,lambda,classical rank,q",d,lam,r,q,
                      "minor row keys", [keys[i] for i in I],
                      "minor columns (tableaux, 0-based boxes)",[names[j] for j in J],
                      "determinant",det,"mod 101",det%101,flush=True)
                break
        print("d,lambda,weight,columns,compressed rows,r(0),q-end,rank range:",
              d,lam,mult,h,len(rows),r,len(ranks)-1,(min(ranks),max(ranks)),flush=True)
    print("TOTAL d,source,classical rank,nullity,found jump:",
          d,total_h,total_r,total_h-total_r,jump,flush=True)
    if d==6:
        assert total_h==410
```
