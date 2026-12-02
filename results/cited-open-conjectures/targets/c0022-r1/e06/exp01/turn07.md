```python
from collections import Counter, defaultdict
from itertools import product
import numpy as np
import sympy as sp

# An infinite family of realized nonmetric orbital schemes: chamber actions
# on finite generalized triangles, quadrangles, and hexagons. In a split
# building these are the cosets G/B; relation w is relative Weyl position w.
# Test all admissible unions, not only unions of the two panel relations.
x, y, lam = sp.symbols("x y lam")
families = defaultdict(list)
exceptional = defaultdict(list)
unresolved = []

def dihedral(m):
    identity = tuple(range(m))
    gens = [tuple(-i % m for i in identity), tuple((1-i) % m for i in identity)]
    W, words, idx = [identity], [()], {identity: 0}
    for i, p in enumerate(W):
        for j, s in enumerate(gens):
            q = tuple(p[v] for v in s)
            if q not in idx:
                idx[q] = len(W)
                W.append(q)
                words.append(words[i] + (j,))
    assert len(W) == 2*m
    step = [[idx[tuple(p[v] for v in s)] for s in gens] for p in W]
    tr = [idx[tuple(p.index(v) for v in identity)] for p in W]
    return words, step, tr

def matrices(words, step, qs, symbolic):
    # From relative position w, crossing a panel of thickness q+1 has q
    # choices at ws if length rises; otherwise one at ws and q-1 at w.
    # A gallery of a fixed reduced type from a chamber to a given chamber
    # of that Weyl position is unique, so matrix multiplication counts the
    # basic-relation neighbors, not paths with an unknown multiplicity.
    r = len(words)
    I = sp.eye(r) if symbolic else np.eye(r, dtype=np.int64)
    T = []
    for j,q in enumerate(qs):
        v = sp.zeros(r) if symbolic else np.zeros((r,r), dtype=np.int64)
        for i,w in enumerate(words):
            h = step[i][j]
            if len(words[h]) > len(w):
                v[i,h] = q
            else:
                v[i,h], v[i,i] = 1, q-1
        T.append(v)
    byword = {(): I}
    for w in words[1:]:
        v = byword[w[:-1]] @ T[w[-1]]
        byword[w] = v.applyfunc(sp.expand) if symbolic else v
    return [byword[w] for w in words]

def layers(T):
    r = len(T)
    L = np.full(r,-1,int)
    L[0] = d = 0
    front = L == 0
    while True:
        front = T[front].any(axis=0) & (L<0)
        if not front.any(): return L,d
        d += 1
        L[front] = d

def exprname(w):
    return "".join("st"[j] for j in w) or "1"

def screen(m, part, p, q):
    words,step,tr = dihedral(m)
    r = len(words)
    params = sorted((p.free_symbols | q.free_symbols), key=str)
    sub = {v:0 for v in params}
    # Supports are identical throughout each stratum: the only nonzero
    # transition weights are products/sums of 1, q_i and (q_i-1).
    P = matrices(words,step,[int(p.subs(sub)),int(q.subs(sub))],False)
    for i,v in enumerate(P):
        assert np.array_equal(np.flatnonzero(v[0]),[i])
    # Test whether any basic undirected relation is itself P-polynomial.
    if any(tr[i]==i and layers(P[i])[1]==r-1 for i in range(1,r)):
        print(m,part,"metric source, omitted")
        return
    atoms = [tuple(sorted({i,tr[i]})) for i in range(1,r) if i<=tr[i]]
    unions = [()]
    for a in atoms:
        unions += [I+a for I in unions if len(I)+len(a)<=r-5]
    symP = None
    C = Counter()
    for I in unions[1:]:
        C["unions"] += 1
        T = sum((P[j] for j in I),np.zeros_like(P[0]))
        L,d = layers(T)
        if (L<0).any(): C["disconnected"]+=1; continue
        if d<5: C["short"]+=1; continue
        C["long"]+=1
        if symP is None:
            symP = matrices(words,step,[p,q],True)
        M = sum((symP[j] for j in I),sp.zeros(r))
        layer = [np.flatnonzero(L==i).tolist() for i in range(d+1)]
        rows = [[sp.expand(sum(M[j,k] for k in K)) for K in layer] for j in range(r)]
        eq = {sp.expand(a-b) for K in layer for j in K[1:]
              for a,b in zip(rows[j],rows[K[0]])} - {sp.S.Zero}
        b = tuple(rows[K[0]][i+1] for i,K in enumerate(layer[:-1]))
        c = tuple(rows[K[0]][i-1] for i,K in enumerate(layer) if i)
        Iword = tuple(exprname(words[i]) for i in I)
        witness = (m,part,Iword)
        if not eq:
            families[(b,c)].append((witness,p,q))
            C["DR_all_parameters"]+=1
            continue
        if not params:
            C["nonDR"]+=1
            continue
        if len(params)==1:
            v=params[0]
            gcd=sp.polys.polytools.terms_gcd(next(iter(eq)))
            for f in eq:
                gcd=sp.gcd(gcd,f)
                if not sp.sympify(gcd).has(v): break
            rr=[t for t in sp.polys.polytools.ground_roots(gcd,v)
                if t.is_integer and t>=0]
            if not rr:
                C["nonDR"]+=1
                continue
            for t in rr:
                assert all(f.subs(v,t)==0 for f in eq)
                arr=(tuple(a.subs(v,t) for a in b),tuple(a.subs(v,t) for a in c))
                exceptional[arr].append((witness,p.subs(v,t),q.subs(v,t)))
            C["DR_exceptional"]+=1
            continue
        # Coefficient certificate on x,y >= 0. A nonzero constant of
        # the same sign as all other coefficients rules out every pair.
        polys=[sp.Poly(f,*params) for f in eq]
        if any(f.TC()!=0 and (all(t>=0 for t in f.coeffs()) or
                               all(t<=0 for t in f.coeffs())) for f in polys):
            C["nonDR"]+=1
        else:
            unresolved.append((witness,[sp.factor(f) for f in eq]))
            C["unresolved"]+=1
    print(m,part,dict(C),flush=True)

for m in (3,4,6):
    specs=[("thin",1,1),("equal thick",2+x,2+x)]
    if m%2==0:
        specs += [("thin/thick",1,2+x),("thick/thin",2+x,1),
                  ("s<t thick",2+x,3+x+y),("t<s thick",3+x+y,2+x)]
    for name,p,q in specs:
        screen(m,name,sp.sympify(p),sp.sympify(q))

print("All-parameter survivor arrays:")
for arr,ids in families.items():
    print(arr,"number of source unions",len(ids),"first (gon,stratum,words;q_s,q_t)",ids[0])
print("Exceptional integer-parameter survivors:",dict(exceptional))
print("Unresolved bivariate systems:",len(unresolved),unresolved[:5])

# Exact comparison for every equal-order hexagon chamber graph, not merely
# for a few field sizes. Write t=sqrt(3q) so all cosines become rational.
q,t=sp.symbols("q t")
b=(2*q,)+(q,)*5+(0,)
c=(0,)+(1,)*5+(2,)
a=[2*q-i-j for i,j in zip(b,c)]
prev,chi=1,lam
for j in range(1,7):
    prev,chi=chi,sp.expand((lam-a[j])*chi-b[j-1]*c[j]*prev)
expected=(lam-2*q)*(lam+2)*(lam+1-q)*((lam+1-q)**2-q)*((lam+1-q)**2-3*q)
assert sp.expand(chi-expected)==0
print("Hexagon flag layer charpoly:",sp.factor(chi))
# q>=1 gives 2q>q-1+sqrt(3q), since (q+1)^2-3q=q^2-q+1>0.
theta=q-1+t
u=[sp.S.One,theta/(2*q)]
for j in range(1,6):
    u.append(((theta-a[j])*u[-1]-c[j]*u[-2])/b[j])
u=[sp.factor(v.subs(q,t*t/3)) for v in u]
assert sp.factor((theta.subs(q,t*t/3)-a[6].subs(q,t*t/3))*u[6]-2*u[5])==0
print("Hexagon flag theta1=q-1+sqrt(3q); cosines in t=sqrt(3q):",u)
for i,j in ((4,5),(4,6),(5,6)):
    F=sp.factor(i*i*(1-u[j])-j*j*(1-u[i]))
    A,B=map(lambda f:sp.Poly(f,t),sp.fraction(F))
    lower=sp.Rational(61,25)
    assert lower**2<6
    roots=(A.count_roots(lower,sp.oo),B.count_roots(lower,sp.oo))
    print("D",i,j,F,"num/den root counts on [61/25,infinity)",roots,
          "sign at t=3",sp.sign(F.subs(t,3)),
          "q=1 exact",sp.simplify(F.subs(t,sp.sqrt(3))))
```
