```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb
import sympy as sp

t = sp.Symbol("t")
parts = (2, 4, 6, 8, 10)
indices = (3, 5, 7, 9)
B = 64  # Encode x^a y^b by B*a+b; total degree never exceeds 32.

@cache
def image(a, b, c, r):
    # [u^r] X^a Y^b Z^c. Expand one factor by X=x+uYZ, etc.
    if r == 0:
        return {B*a+b: 1}
    if a:
        base, branch, shift = (a-1,b,c), (a-1,b+1,c+1), B
    elif b:
        base, branch, shift = (a,b-1,c), (a+1,b-1,c+1), 1
    elif c:
        base, branch, shift = (a,b,c-1), (a+1,b+1,c-1), 0
    else:
        return {}
    out = {k+shift: v for k,v in image(*base,r).items()}
    for k,v in image(*branch,r-1).items():
        out[k] = out.get(k,0) + v
    return out

@cache
def forest(alpha):
    if not alpha:
        return {B: 1}  # The root alone has even outdegree at even level.
    old, r = forest(alpha[:-1]), alpha[-1]
    n = 1 + sum(alpha[:-1])
    out = {}
    for key, w in old.items():
        a,b = divmod(key,B)
        for k,v in image(a,b,n-a-b,r).items():
            out[k] = out.get(k,0) + w*v
    # At x=y=z=1 each slot has the Catalan series C=1+u*C^2.
    assert sum(out.values())*(n+2*r) == sum(old.values())*n*comb(n+2*r,r)
    return out

def row(F, i):
    coeff = Counter()
    for key,w in F.items():
        a,b = divmod(key,B)
        if a//2 == i:
            coeff[b//2] += w
    return sp.Poly.from_dict({(j,):v for j,v in coeff.items()}, t, domain=sp.ZZ)

def variations(values):
    signs = [1 if v>0 else -1 for v in values if v]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def sturm_certificate(R):
    S = R.sqf_part()
    chain = [S]
    p,q = S,S.diff().primitive()[1]
    while not q.is_zero:
        chain.append(q)
        # Positive-leading divisor makes prem a POSITIVE multiple of rem.
        h = -p.prem(q if q.LC()>0 else -q)
        p,q = q,h.primitive()[1]
    assert chain[-1].degree() == 0
    return (S.degree(),
            variations([p.LC()*(-1)**p.degree() for p in chain]),
            variations([p.nth(0) for p in chain]),
            variations([p.LC() for p in chain]))

def dyadic_between(l, h):
    den = 1
    while True:
        n = int(sp.floor(l*den)) + 1
        if n < h*den:
            return sp.Rational(n,den)
        den *= 2

sturm, interlace = Counter(), Counter()
bounds = {i:None for i in indices}
summands = {i:[] for i in indices}
failures = 0

for alpha in permutations(parts):
    F = forest(alpha)
    final = forest(alpha+(1,))
    for i in indices:
        P,A = row(F,i-1),row(F,i)
        d = 16-i
        U = P.mul_ground(d) + sp.Poly(1-t,t)*P.diff()
        R = A.mul_ground(2*i+1) + U.mul_ground(2)
        assert R == row(final,i)
        assert (P.degree(),A.degree(),U.degree(),R.degree()) == (d,d-1,d-1,d-1)
        sf,vm,v0,vp = sturm_certificate(R)
        sturm[i,R.degree(),sf,vm,v0,vp] += 1
        if vm-vp < sf:
            failures += 1
            print("COUNTEREXAMPLE",alpha+(1,),"i",i,"R ascending",
                  R.all_coeffs()[::-1],"squarefree degree",sf,
                  "variations (-inf,0,+inf)",(vm,v0,vp),flush=True)

        # Joint exact isolation orders distinct roots even if two inputs
        # share a root: such a root gets one rank and both input indices.
        iso = sp.intervals([p.as_expr() for p in (P,A,U)],
                           strict=True, eps=sp.Rational(1,65536))
        ranks = [[],[],[]]
        for k,(interval,hits) in enumerate(iso):
            for j,mult in hits.items():
                ranks[j].extend([k]*mult)
        pr,ar,ur = ranks
        real = tuple(map(len,ranks)) == (d,d-1,d-1)
        simple = real and all(len(set(v))==len(v) for v in ranks)
        adjacent = real and all(pr[j]<ar[j]<pr[j+1] for j in range(d-1))
        polar = real and all(pr[j]<ur[j]<pr[j+1] for j in range(d-1))
        strict = real and all(max(ar[j],ur[j]) < min(ar[j+1],ur[j+1])
                              for j in range(d-2))
        weak = real and all(max(ar[j],ur[j]) <= min(ar[j+1],ur[j+1])
                            for j in range(d-2))
        interlace[i,simple,adjacent,polar,strict,weak] += 1

        # Intersect the separating gaps across permutations, if possible.
        summands[i].extend((A,U))
        if strict and bounds[i] is not False:
            gaps = [(iso[max(ar[j],ur[j])][0][1],
                     iso[min(ar[j+1],ur[j+1])][0][0]) for j in range(d-2)]
            if bounds[i] is None:
                bounds[i] = gaps
            else:
                bounds[i] = [(max(a,c),min(b,e))
                             for (a,b),(c,e) in zip(bounds[i],gaps)]
        else:
            bounds[i] = False

        if alpha == parts and i == 9:
            print("EXAMPLE",alpha+(1,),"i",i,"R ascending",R.all_coeffs()[::-1],
                  "squarefree degree and variations",(sf,vm,v0,vp),flush=True)

print("STURM (i,degree,squarefree_degree,Vminus,Vzero,Vplus):",sorted(sturm.items()))
print("INTERLACING (i,all_simple_real,adjacent_strict,polar_strict,common_strict,common_weak):",
      sorted(interlace.items()))
print("ROWS",sum(sturm.values()),"COUNTEREXAMPLES",failures,
      "DISTINCT NEGATIVE ZEROS",sum((vm-v0)*n for (_,_,_,vm,v0,_),n in sturm.items()))
for i,gaps in bounds.items():
    if gaps and all(l<h for l,h in gaps):
        mesh = [dyadic_between(l,h) for l,h in gaps] + [sp.Integer(0)]
        for p in summands[i]:
            signs = [(-1)**p.degree()*sp.sign(p.LC())] + [sp.sign(p.eval(x)) for x in mesh]
            assert all(a*b==-1 for a,b in zip(signs,signs[1:]))
        print("SHARED SIGN MESH",i,"-infinity,",", ".join(map(str,mesh)))
    else:
        print("NO FAMILY-WIDE MESH CERTIFIED FROM THESE INTERVALS",i)
```
