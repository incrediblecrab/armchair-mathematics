```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
from fractions import Fraction
import sympy as sp

# Last test: joint stability failed for FLF, but homogeneous Lorentzianity
# would suffice. Use the actual degree accounting: every free-edge copy
# is either a traversal T, an eligible nontraversal Y, or an ineligible
# nontraversal Z. Test both before and after the positive map Y -> U+Z.
def C(n,k): return comb(n,k) if 0 <= k <= n else 0
@lru_cache(None)
def fac(n): return factorial(n)

def layer(a,b,c,ell,h0,h2):
    # At h1: all a incoming copies and ell of b outgoing copies are eligible.
    F=Counter()
    m=a+c-h0
    for i in range(max(0,m-c),min(m,a)+1):
        for j in range(max(0,h2-c+m-i),min(h2,b)+1):
            w=C(a,i)*C(c,m-i)*C(c-m+i,h2-j)
            for v in range(max(0,j-b+ell),min(j,ell)+1):
                g=w*C(ell,v)*C(b-ell,j-v)
                for e in range(i+v+1):
                    for f in range(j-v+1):
                        q=a-i+e+f
                        y=ell+i-e
                        F[q,y]+=g*C(i+v,e)*C(j-v,f)
    return +F

def optional(F):
    H=Counter()
    for (q,y),v in F.items():
        for k in range(y+1): H[q,k]+=v*C(y,k)
    return H

def lorentz(F,d):
    # A homogeneous 3-coordinate M-convex support is exactly an integral
    # simplex cut by coordinate upper/lower bounds (two-element subset
    # constraints are complementary singleton constraints).
    triples=[(q,k,d-q-k) for q,k in F]
    low=list(map(min,zip(*triples))); hi=list(map(max,zip(*triples)))
    assert min(low)>=0
    for q in range(low[0],hi[0]+1):
        for k in range(max(low[1],d-q-hi[2]),min(hi[1],d-q-low[2])+1):
            if (q,k) not in F: return ('support hole',(q,k,d-q-k))
    H={(q,k):F[q,k]*fac(q)*fac(k)*fac(d-q-k) for q,k in F}
    for q in range(d-1):
        for k in range(d-1-q):
            a=H.get((q+2,k),0); b=H.get((q,k+2),0); c=H.get((q,k),0)
            x=H.get((q+1,k+1),0); y=H.get((q+1,k),0); z=H.get((q,k+1),0)
            minors=(a*b-x*x,a*c-y*y,b*c-z*z)
            det=a*b*c+2*x*y*z-a*z*z-b*y*y-c*x*x
            if max(minors)>0 or det<0:
                return ('Hessian',(q,k,d-2-q-k),(a,b,c,x,y,z),minors,det)
    return None

seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
factors=((1,4),(1,7),(4,7),(5,7))
V=sp.symbols('a0 a1 a2 x0 x1 x2')
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
assert not any(cross(e,f) for e,f in combinations(factors,2))
@lru_cache(None)
def pto(e):
    i,j=e
    if j-i in (1,8): return sp.Integer(1)
    if e in seed: return V[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    def P(a,b): return pto(tuple(sorted((a,b))))
    return sp.cancel((P(i,k)*P(j,l)+P(i,l)*P(j,k))/P(k,l))

rad=48; U=[rad**i for i in range(6)]
def direct(p):
    assert 2*sum(p)+2<rad
    M={0:1}
    for e,n in zip(factors,p):
        top,bot=sp.fraction(pto(e))
        assert bot==sp.prod(v for v,f in zip(V,seed) if cross(e,f))
        terms=[(sum(a*w for a,w in zip(u,U)),int(c)) for u,c in sp.Poly(top,*V).terms()]
        for _ in range(n):
            P=defaultdict(int)
            for u,c in M.items():
                for v,w in terms:P[u+v]+=c*w
            M=P
    return M

stats=Counter(); obs={}; best=None
for d in range(9,15):
    for a in range(1,d-2):
        for b in range(2,d-a):
            c=d-a-b
            for ell in range(1,b):
                p=(a,c,ell,b-ell)
                check=p in {(3,1,3,2),(2,3,2,4),(4,4,3,2),(1,3,2,7)}
                P=direct(p) if check else None
                if check:
                    expect=defaultdict(set)
                    for u in P:
                        ac=tuple(u//w%rad for w in U)
                        expect[ac[3],ac[5]].add(u-ac[4]*U[4])
                    den=tuple(sum(m for e,m in zip(factors,p) if cross(e,f)) for f in seed)
                stats['power vectors']+=1
                for h0 in range(a+c+1):
                    for h2 in range(b+c+1):
                        F=layer(a,b,c,ell,h0,h2)
                        if not F:continue
                        H=optional(F); stats['nonempty two-load layers']+=1
                        for name,G in [('mandatory',F),('optional',H)]:
                            fail=lorentz(G,a+b)
                            if fail:
                                stats[name+' '+fail[0]+' obstructions']+=1
                                obs.setdefault(name,(p,h0,h2,sorted(G.items()),fail))
                        if not check:continue
                        for root in expect[h0,h2]:
                            A=tuple(root//w%rad for w in U)[:3]
                            k=A[1]-b-h0+h2
                            arr=[H.get((q,k),0)*C(c+a-h0,A[0]-a-h2+q)
                                 *C(b+c-h2,A[2]-c-q+h0) for q in range(a+b+1)]
                            assert arr==[P.get(root+q*U[4],0) for q in range(a+b+1)]
                            stats['whole rows matched to Ptolemy']+=1
                            for q in range(1,len(arr)-1):
                                L,M,R=arr[q-1:q+2]
                                if not L*R:continue
                                stats['actual Laurent triples']+=1
                                ctr=tuple((root+q*U[4])//w%rad-g for w,g in zip(U,den))
                                n,v=M*M,L*R
                                if best is None or n*best[1]<v*best[0]:
                                    best=(n,v,p,ctr,(L,M,R))
                                if n<v:
                                    print("PTOLEMY VIOLATION",seed,factors,p,seed[4],ctr,(L,M,R),flush=True)
                                    raise SystemExit
print("FLF homogeneous lift; exhaustive positive powers of (14,17,47,57) through degrees 9..14:",dict(stats))
for name,data in obs.items():
    print(name,"first obstruction to Lorentzianity ONLY: powers,h0,h2,coefficient map,certificate",data)
print("Actual minimum M^2/LR among Ptolemy-checked rows:",Fraction(*best[:2]),"powers,35-center,triple",best[2:])
```
