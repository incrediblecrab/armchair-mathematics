```python
from itertools import combinations_with_replacement
from collections import Counter
from fractions import Fraction as F
from math import factorial, prod
from pathlib import Path
import json, tempfile
import numpy as np
from scipy.optimize import linprog

E, L, K = 255, 33, 66
def sub(A, B):
    return A & B == A

def primal_rank(S):
    span = {0}
    for i in range(1, 8):
        if S & (1 << (i-1)):
            span |= {x ^ i for x in span}
    return min(3, len(span).bit_length()-1 + int(bool(S & 128)))

rk = [S.bit_count()-3+primal_rank(E ^ S) for S in range(256)]
flats = [S for S in range(256) if all(rk[S | (1 << i)] > rk[S]
         for i in range(8) if not S & (1 << i))]
assert rk[E] == 5 and L in flats and K in flats and rk[L] == rk[K] == 2
special = {15, 29, 108, 158, 204}
assert special <= set(flats)
base = {G: (8 if G == E else 5 if G in special else
            3*sub(3,G) + 2*sub(12,G)) for G in flats}
def mobius(z):
    y = {}
    for G in flats:
        a = z[G] - sum(c for H,c in y.items() if sub(H,G))
        if a:
            y[G] = a
    return y

def binom(a,k):
    return prod(a-j for j in range(k)) // factorial(k)

# LLPP: chi(product of 1-[L_H^{-1}]) is the dragon Hall-Rado
# indicator. At total degree four the same indicator is the Chow degree.
def hall(word):
    unions = [(0, 0)]
    for G in word:
        new = [(H | G, k+1) for H,k in unions]
        if any(rk[H] <= k for H,k in new):
            return False
        unions += new
    return True

def numbers(s,t):
    y = mobius({G: base[G]+s*sub(L,G)+t*sub(K,G) for G in flats})
    Q, V = 0, 0
    for k in range(5):
        for w in combinations_with_replacement(y,k):
            if hall(w):
                m = Counter(w)
                Q += (-1)**k * prod(binom(y[g],n) for g,n in m.items())
                if k == 4:
                    V += (24 // prod(factorial(n) for n in m.values())
                          * prod(y[g]**n for g,n in m.items()))
    return (V,Q)

nodes = { (s,t):numbers(s,t) for s in (0,1) for t in (0,1) }
def coeff(j):
    a,b,c,d = [nodes[p][j] for p in [(0,0),(1,0),(0,1),(1,1)]]
    return a,b-a,c-a,d-b-c+a
print("flat counts",sorted(Counter(rk[g] for g in flats).items()),
      "base simplicial coefficients",mobius(base))
print("nodes (V,Q)",nodes,"coefficients [1,s,t,st]",coeff(0),coeff(1),flush=True)

def rat(x):
    return F(float(x)).limit_denominator(1000000)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

# Variables: one unrestricted mass for each point in B\P, then t.
# Every returned float solution and dual certificate is reconstructed
# over Q and checked using exclusively integer or Fraction arithmetic.
def project(P,B,s):
    bits = [1<<i for i in range(8) if (B^P) & (1<<i)]
    mid = [G for G in flats if G != P and G != B and sub(P,G) and sub(G,B)]
    z = lambda G: base[G]+s*sub(L,G)
    k = lambda G: int(sub(K,G))-int(sub(K,P))
    eq,rhs = [1]*len(bits)+[-k(B)],z(B)-z(P)
    A = [[-int(bool(G&i)) for i in bits]+[k(G)] for G in mid]
    b = [z(P)-z(G) for G in mid]
    cost = [0]*len(bits)+[1]
    A.append([-x for x in cost]); b.append(0)
    labels = mid+["t>=0"]
    free = (None,None)
    sol = linprog(cost,A_ub=A,b_ub=b,A_eq=[eq],b_eq=[rhs],
                  bounds=free,method="highs")
    if sol.status == 2:
        # y >= 0, y A + mu eq = 0, y b + mu rhs = -1.
        mat = [list(row)+[v] for row,v in zip(zip(*A),eq)]+[b+[rhs]]
        alt = linprog([0]*(len(b)+1),A_eq=mat,b_eq=[0]*len(cost)+[-1],
                      bounds=[(0,None)]*len(b)+[free],method="highs")
        assert alt.success
        u = list(map(rat,alt.x))
        assert min(u[:-1]) >= 0 and [dot(row,u) for row in mat] == [0]*len(cost)+[-1]
        return None, [], [(str(g),str(v)) for g,v in zip(labels+["total"],u) if v]
    assert sol.success,sol.message
    x = list(map(rat,sol.x))
    assert dot(eq,x) == rhs and all(dot(a,x)<=v for a,v in zip(A,b))
    y = list(map(rat,sol.ineqlin.marginals))
    mu = rat(sol.eqlin.marginals[0])
    assert max(y)<=0 and dot(b,y)+mu*rhs == x[-1]
    assert all(dot(col,y)+mu*e == c for col,e,c in zip(zip(*A),eq,cost))
    dual = [(str(g),str(v)) for g,v in zip(labels+["total"],y+[mu]) if v]
    # A unit of the K pencil extends the endpoint witness to every larger t.
    direction = [0]*len(bits)
    if k(B):
        direction[next(j for j,i in enumerate(bits) if i&K)] = 1
    ray = direction+[1]
    assert dot(eq,ray)==0 and all(dot(a,ray)<=0 for a in A)
    return x[-1], list(zip(bits,map(str,x[:-1]),direction)), dual

cert = {}
for s in (0,1,2):
    rows = {}
    for P in flats:
        for B in flats:
            if P!=B and sub(P,B):
                rows[P,B] = project(P,B,s)
    bad = [(p,d) for p,(t,x,d) in rows.items() if t is None]
    lo = max(t for t,x,d in rows.values() if t is not None)
    tight = [(p,d) for p,(t,x,d) in rows.items() if t == lo]
    print("s",s,"intervals",len(rows),"infeasible",len(bad),"examples",bad[:3],
          "largest finite lower bound",lo,"tight examples",tight[:3],flush=True)
    print("  projected [12,255]",rows[12,255],flush=True)
    for j,name in enumerate(("V","Q")):
        a,b,c,d=coeff(j)
        print(" ",name,"=",a+b*s,"+",c+d*s,"* t")
    cert[str(s)] = {f"{P},{B}":{"min_t":None if t is None else str(t),
                                 "bit_mass_direction":x,"dual":d}
                    for (P,B),(t,x,d) in rows.items()}

out = Path(tempfile.mkdtemp(prefix="fano_pencils_"))/"intervals.json"
out.write_text(json.dumps(cert))
print("exact interval certificates:",out)
```
