```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from sympy import ZZ, Poly, symbols
from sympy.polys.rings import ring

A,t,x = ring("t,x", ZZ)
X = symbols("x")
def vec(P):
    return tuple(A(z) for z in P)
def dot(a,b):
    return sum(i*j for i,j in zip(a,b))
def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
def project(q,L,c):
    h,w=dot(L,c),dot(L,q)
    assert h
    return tuple(h*z-w*y for z,y in zip(q,c))
@lru_cache(None)
def factors(z):
    assert z
    return frozenset(f for f,e in z.factor_list()[1])
@lru_cache(None)
def resfac(f,g):
    # The first ring variable is t; g may be vertical.
    h=f.resultant(g)
    assert h, (f,g)
    return frozenset(str(v) for v,e in h.factor_list()[1])
@lru_cache(None)
def real(h):
    return Poly(h.replace("^","**"),X).count_roots(-float('inf'),float('inf'))>0

families={
  1: ([(1,0,0),(0,1,0),(-1,1,0),(1,x,0),(0,0,1),(1,1,1),(1,0,1),(0,1,1),(-1,-1,0)],
      {"x","x + 1","x - 1"}),
  2: ([(1,0,0),(0,1,0),(1,x,0),(1-x,x,0),(0,0,1),(1,1,1),(x-1,0,x),(0,1,1),(-1,-1,0)],
      {"2*x - 1","x","x - 1"}),
  15: ([(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,0,x),(-1,-x,x*x-x),(1,x,x),(0,-1,x-1),(-1,-1,0)],
       {"x","x - 1","x**2 - x + 1"})}
for typ,(coords,excluded) in families.items():
    P=list(map(vec,coords))
    incidence={}
    for a,b in combinations(range(9),2):
        N=cross(P[a],P[b])
        I=tuple(c for c in range(9) if not dot(N,P[c]))
        incidence.setdefault(I,N)
    S=sorted(I for I in incidence if 8 not in I)
    assert len(S)==11
    L=[incidence[I] for I in S]
    r=min(range(8),key=lambda r:(-sum(r in I for I in S),r))
    through=[k for k in range(11) if r in S[k]]
    outside=[k for k in range(11) if r not in S[k]]
    def guards(k,q):
        # A blue cannot lie on another red support or on any p-red line.
        bad=set()
        for I,N in incidence.items():
            if I==S[k]: continue
            h=dot(N,q)
            if not h: return None
            bad.update(factors(h))
        return bad
    outcomes=Counter(); special=set(); curves=[]; example=None
    for i,j in combinations(outside,2):
        a,b=S[i][:2]
        q=tuple(u+t*v for u,v in zip(P[a],P[b])) # omitted point is the red b
        bj=project(q,L[j],P[r])
        bad0=guards(i,q); badj=guards(j,bj)
        if bad0 is None or badj is None:
            outcomes["impossible seed"]+=1; continue
        bad0=bad0|badj
        clauses=[]
        for k in through:
            atoms=set(); generic=False
            for c in range(9):
                if c in S[i] or c in S[k]: continue
                bk=project(q,L[k],P[c])
                badk=guards(k,bk)
                if badk is None: continue
                for d in range(9):
                    if d in S[j] or d in S[k] or d==c: continue
                    F=dot(cross(bj,bk),P[d])
                    if not F:
                        generic=True; break
                    atoms.update(f for f in factors(F) if f not in bad0 and f not in badk
                                 and str(f) not in excluded)
                if generic: break
            if not generic: clauses.append((k,atoms))
            if not generic and not atoms: break
        clauses.sort(key=lambda z:(len(z[1]),z[0]))
        if not clauses:
            curves.append((i,j,"unrestricted")); outcomes["curve"]+=1; continue
        finite=set(); shared=set()
        for f in sorted(clauses[0][1],key=str):
            if f.degree(0)==0:
                finite.add(str(f)); continue
            allowed=None
            for k,atoms in clauses[1:]:
                if f in atoms: continue
                roots=set()
                for g in atoms:
                    roots.update(resfac(f,g))
                roots.difference_update(excluded)
                allowed=roots if allowed is None else allowed&roots
                if not allowed: break
            if allowed is None: shared.add(str(f))
            else: finite.update(allowed)
        finite={h for h in finite if h not in excluded and real(h)}
        if shared: curves.append((i,j,sorted(shared)))
        outcomes["curve" if shared else ("finite" if finite else "excluded")]+=1
        special.update(finite)
        if example is None:
            example=(S[i],S[j],[(S[k],len(atoms)) for k,atoms in clauses],sorted(shared),sorted(finite))
    print("TYPE",typ,"witness red",r,"supports",S,"through",through,
          "seed counts",dict(outcomes),flush=True)
    print("real exceptional factors",sorted(special),"curve branches",curves,
          "first seed",example,flush=True)
    factors.cache_clear(); resfac.cache_clear()
```
