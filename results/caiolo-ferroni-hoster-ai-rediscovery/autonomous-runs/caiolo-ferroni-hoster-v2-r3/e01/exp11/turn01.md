```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, factorial
import sympy as sp

# Parameter order throughout: (m,p,n,q), i.e. B(4,m,p) and B(5,n,q).
@cache
def power(a, k):
    # Coefficient for k ordered nonconstant line factors, indexed by power of s.
    if not k:
        return {0: 1} if not any(a) else {}
    if not k <= sum(a) <= 2*k:
        return {}
    out = Counter()
    for i, v in enumerate(a):
        if not v:
            continue
        choices = [((i,), 1)]
        if v >= 2:
            choices.append(((i,i), 0))
        choices.extend(((i,j), 1) for j in range(i+1, len(a)) if a[j])
        for indices, e in choices:
            b = list(a)
            for u in indices:
                b[u] -= 1
            for f, c in power(tuple(b), k-1).items():
                out[e+f] += c
    return out

@cache
def branch(a, d):
    b = tuple(v for v in a if v)
    if sum(b) == d:
        b = b[:-1]  # The top is unique, regardless of the jump into it.
    return [(k,e,c) for k in range(sum(b)+1) for e,c in power(b,k).items()]

stable = [s for s in range(32) if not (s & (s << 1))]
G = defaultdict(lambda: [0]*4)
for mask in range(64):
    ranks = [i+1 for i in range(6) if mask >> i & 1]
    jumps = tuple(v-u for u,v in zip([0]+ranks, ranks))
    weight = [0]*4
    for s in stable:
        if not (mask & s):
            weight[s.bit_count()] += (-1)**(6-s.bit_count()-mask.bit_count())
    for a in product(*(range(v+1) for v in jumps)):
        b = tuple(v-u for v,u in zip(jumps,a))
        if sum(a)>4 or sum(b)>5:
            continue
        for i,j,c in branch(a,4):
            for k,l,e in branch(b,5):
                row = G[i,j,k,l]
                for h in range(4):
                    row[h] += c*e*weight[h]
G = {u:v for u,v in G.items() if any(v)}

def gamma(m,p,n,q):
    out = [0]*4
    for (i,j,k,l),row in G.items():
        w = comb(m,i)*p**j*comb(n,k)*q**l
        for h in range(4):
            out[h] += w*row[h]
    return tuple(out)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def branch_mu(h,s,d):
    v = [1]+[0]*(d-1)
    for _ in range(h):
        v = [u-(s*v[i-1] if i>=1 else 0)+((s-1)*v[i-2] if i>=2 else 0)
             for i,u in enumerate(v)]
    return v+[-sum(v)]

def mobius_check(params,g):
    m,p,n,q = params
    v,w = branch_mu(m,p,4),branch_mu(n,q,5)
    assert g[0] == sum(a*b for i,a in enumerate(v) for j,b in enumerate(w) if i+j<=6)

t = sp.symbols("t")
T = sp.Poly(t,t,domain=sp.QQ)
D = max(map(sum,G))
basis = [T**0]
for k in range(1,D+1):
    basis.append((basis[-1]*(T-(k-1))).mul_ground(sp.Rational(1,k)))

for direction in [(1,0,5,2),(0,7,1,0),(2,5,1,3),(30,1,1,0),(1,0,30,1),(0,1,0,40)]:
    at = lambda v: tuple(3+v*u for u in direction)
    vals = [gamma(*at(v)) for v in range(D+1)]
    polys = []
    for col in zip(*vals):
        p0 = 0*T
        for B in basis:
            p0 += B.mul_ground(col[0])
            col = [y-x for x,y in zip(col,col[1:])]
        polys.append(p0)
    check = gamma(*at(D+1))
    assert tuple(p.eval(D+1) for p in polys) == check
    mobius_check(at(2),gamma(*at(2)))
    delta = disc(polys)
    assert delta.eval(0)>0
    intervals = ([] if all(v>=0 for v in delta.all_coeffs())
                 else delta.intervals(inf=0,eps=sp.Rational(1,8)))
    print("ray 3+t*",direction,"disc degree",delta.degree(),"nonnegative-axis roots",intervals)
    test = {0}
    for (lo,hi),mult in intervals:
        test.update(range(max(0,int(lo)-1),int(hi)+3))
    for v in sorted(test):
        if delta.eval(v)<0:
            print("COUNTEREXAMPLE",at(v),gamma(*at(v)),disc(gamma(*at(v))))

g = gamma(3,3,3,3)
mobius_check((3,3,3,3),g)
print("base gamma and discriminant:",g,disc(g))

# Global sign test. Expand 144*gamma in ordinary monomials in
# (m-3,p-3,n-3,q-3); 144 = 3!4! clears all denominators.
@cache
def shifted(k, falling):
    v = [1]
    for i in range(k):
        c = 3-i if falling else 3
        v = [a*c+b for a,b in zip(v+[0],[0]+v)]
    return tuple(enumerate(v))

P = [Counter() for _ in range(4)]
for (i,j,k,l),row in G.items():
    den = factorial(i)*factorial(k)
    assert 144 % den == 0
    for (u,a),(v,b),(w,c),(z,d) in product(shifted(i,True),shifted(j,False),
                                              shifted(k,True),shifted(l,False)):
        f = (144//den)*a*b*c*d
        for h in range(4):
            P[h][u,v,w,z] += f*row[h]
for h in range(4):
    P[h] = {k:v for k,v in P[h].items() if v}
    assert sum(P[h].values()) == 144*gamma(4,4,4,4)[h]
print("shifted gamma supports/minimum nonzero coefficients:",
      [(len(p),min(p.values())) for p in P])

def addprod(dst, p, q, scale):
    for (i,j,k,l),a in p.items():
        for (u,v,w,z),b in q.items():
            dst[i+u,j+v,k+w,l+z] += scale*a*b

for h in (1,2):
    S = Counter()
    addprod(S,P[h],P[h],1)
    addprod(S,P[h-1],P[h+1],-4)
    vals = [v for v in S.values() if v]
    print("144^2*(g_i^2-4*g_prev*g_next), i =",h,
          "support",len(vals),"minimum nonzero",min(vals),"negative count",
          sum(v<0 for v in vals),"constant",S[(0,0,0,0)])
```

