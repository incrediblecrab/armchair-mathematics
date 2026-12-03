```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from math import gcd
from pathlib import Path
import numpy as np
import sympy as sp

I = np.eye(4, dtype=np.int64)
C = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
S = [I - np.outer(C[:,i], I[i]) for i in range(4)]
F = np.diag([2,2,1,1]) @ I[::-1]
W, inv, idx = [I], [I], {I.tobytes():0}
for j,w in enumerate(W):
    for i,r in enumerate(S):
        z = w@r
        if z.tobytes() not in idx:
            idx[z.tobytes()] = len(W)
            W.append(z)
            inv.append(r@inv[j])
def ix(a): return idx[a.tobytes()]
Wa = np.array(W)
ref = [i for i,w in enumerate(W) if w.trace()==2 and np.array_equal(w@w,I)]
Ra = Wa[ref]
L = [I,S[0],S[3],S[0]@S[3]]
coset, reps = {}, []
for i,w in enumerate(W):
    if i in coset: continue
    coset.update({ix(w@v): len(reps) for v in L})
    reps.append(w)
assert len(reps)==288
left = {r: [coset[ix(W[r]@w)] for w in reps] for r in ref}
wt, owner = [], {}
for j,w in enumerate(W):
    if j in owner: continue
    orb = {ix(v@w@(F@vi@F//2)) for v,vi in zip(W,inv)}
    owner.update(dict.fromkeys(orb,len(wt)))
    wt.append(w)

def positive_classes(U):
    q = 2*U**2
    orders = [abs(int(sp.Matrix(U*w@F-I).det())) for w in wt]
    positive = {}
    for w in (I,S[0]):
        H = sp.Matrix(U*w@F-I)
        d = abs(int(H.det()))
        gens = np.array(H.adjugate().T.tolist(),dtype=np.int64) % d
        zero = (0,0,0,0)
        pts, todo = {zero}, deque([zero])
        while todo:
            v = todo.popleft()
            for g in gens:
                x = tuple(map(int,(v+g)%d))
                if x not in pts: pts.add(x); todo.append(x)
        assert len(pts)==d
        frob = [coset[ix(w@(F@v@F//2))] for v in reps]
        @lru_cache(None)
        def fixed_components(roots):
            sg, todo = {0},deque([0])
            while todo:
                a = todo.popleft()
                for r in roots:
                    b = ix(W[r]@W[a])
                    if b not in sg: sg.add(b); todo.append(b)
            c = sp.cancel(q**len(roots)*len(sg) /
                          sum(sp.Rational(1,orders[owner[ix(W[a]@w)]]) for a in sg))
            assert c.is_Integer
            singles, flags = 0,0
            remaining = set(range(len(reps)))
            while remaining:
                a = min(remaining)
                o, todo = {a},deque([a])
                while todo:
                    b = todo.popleft()
                    for r in roots:
                        z = left[r][b]
                        if z not in o: o.add(z); todo.append(z)
                remaining -= o
                if frob[a] in o:
                    if len(o)==1: singles+=1
                    else: flags+=1
            return len(roots), int(c), singles, flags
        for v in pts-{zero}:
            h = gcd(d,*v)
            v = np.array(v,dtype=np.int64)//h
            n = d//h
            orbit = (Wa@v)%n
            canon = (n,*map(int,orbit[np.lexsort(orbit[:,::-1].T)[0]]))
            if canon in positive: continue
            roots = tuple(ref[i] for i in np.flatnonzero(np.all((Ra@v-v)%n==0,axis=1)))
            positive[canon] = fixed_components(roots)
    G = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
    degree = (q**2+1)*(q**3+1)*(q**6+1)
    family = Counter(positive.values())
    posmass = sp.Rational(q**24,G)
    first, second = sp.S.Zero, sp.S.Zero
    print("q =",q, "| nonidentity semisimple parts meeting P")
    print("N | |C(s)| | M | point components | rank-one flag components | pi(s) | pi(s*v), v!=1")
    for (N,c,singles,flags),M in sorted(family.items()):
        assert N in (0,2,4,6)
        f1 = singles+flags*(1+q**(N//2))
        fv = singles+flags
        assert f1>0 and fv>0
        print(N,c,M,singles,flags,f1,fv if N else "-",sep=" | ")
        posmass += sp.Rational(M*q**N,c)
        first += sp.Rational(M,c)*(f1+(q**N-1)*fv)
        second += sp.Rational(M,c)*(f1**2+(q**N-1)*fv**2)
    print("delta by positive complement:",1-posmass)
    print("pure unipotent sum(pi), sum(pi^2) from rank and transitivity:",
          (1-first)*G,(5-second)*G)
    assert (1-first)*G>=degree and (5-second)*G>=degree**2
    return 1-posmass

assert positive_classes(2)==sp.Rational(200343287,323749075)
assert positive_classes(4)==sp.Rational(88816287710555876,132238634036705625)

q,x = sp.symbols("q x")
G = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
a,b = q-1,q+1
rest = ((q-8)*(q-2)/(16*a**2) + q*(q-2)/(4*a*b)
        + (q-2)/2*(q/(a**2*b) + q/(a*b**2) + q**2/(a**2*(q**2+1)))
        + q**3/(a*(q**3+1)*b) + q**24/G)
D = sp.factor(1-rest)
assert D.subs(q,8)==sp.Rational(200343287,323749075)
print("simplified delta(q):",D)
num,den=sp.fraction(sp.factor(D.diff(q)))
for side,p in (("numerator",num),("denominator",den)):
    coeffs=sp.Poly(p.subs(q,x+8),x).all_coeffs()
    print("derivative",side,"minimum shifted coefficient:",min(coeffs))
    assert min(coeffs)>0
print("local Ree table files:",[str(p) for p in Path.cwd().glob("**/*")
       if p.is_file() and any(k in p.name.lower() for k in ("2f4","ree","malle"))][:30])
```
