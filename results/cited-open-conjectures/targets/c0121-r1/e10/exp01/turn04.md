```python
from functools import cache
from itertools import product
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial, gcd, lcm
from scipy.optimize import linprog
from time import monotonic

# Follow the two observed obstructions: the non-real-rooted (52,12,1)
# and the squarefree row whose individual modes are two positions apart.
# Add arbitrarily many copies of ONE of the nine compatible factors.
cases=[
    (((0,2),(2,4),(2,7),(4,6),(4,7)),
     ((0,6),(1,6),(2,4),(2,6),(4,6)),
     (1,1,2,0,0,0,0,1,1),(-1,1,-1,-2,0,-2,-1,-2,1,-1),0,(52,12,1)),
    (((1,7),(2,7),(3,7),(4,6),(4,7)),
     ((0,6),(1,6),(2,4),(2,6),(4,6)),
     (1,1,1,1,1,1,1,1,1),(0,-1,2,-2,-1,-2,0,-3,-1,1),-1,(8,22,12))
]
def reflect(e): return tuple(sorted((-x)%14 for x in e))
local=((1,3),(3,5),(5,7))
arcs=((1,13),(3,11),(5,9))+local+tuple(map(reflect,local))
def cross(a,b,u,v): return a<u<b<v or u<a<v<b
rad=4096
U=tuple(rad**i for i in range(11))
def encode(x): return sum(a*b for a,b in zip(x,U))
def decode(x,n):
    r=[]
    for _ in range(n):
        d=(x+rad//2)%rad-rad//2
        r.append(d)
        x=(x-d)//rad
    assert x==0
    return tuple(r)
def mul(P,Q):
    R=Counter()
    for x,c in P.items():
        for y,d in Q.items(): R[x+y]+=c*d
    return R
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def rows(P):
    R=defaultdict(Counter)
    for k,c in P.items():
        v=decode(k,11)
        R[v[:10]][v[10]]+=c
    return R
def experiment(case):
    L,R,m,r,lo,ref=case
    T=L+tuple(map(reflect,R))+((0,7),)
    @cache
    def arc(a,b):
        if b-a in (1,13): return {0:1}
        if (a,b) in T: return {U[T.index((a,b))]:1}
        t,(u,v)=next((t,e) for t,e in enumerate(T) if cross(a,b,*e))
        i,j,k,l=sorted((u,v,a,b))
        P=mul(arc(i,j),arc(k,l))+mul(arc(i,l),arc(j,k))
        return {x-U[t]:c for x,c in P.items()}
    factors=[arc(*e) for e in arcs]
    M={0:1}
    for G,n in zip(factors,m):
        for _ in range(n): M=mul(M,G)
    Mrows={encode(v):p for v,p in rows(M).items()}
    assert Mrows[encode(r)]==dict(enumerate(ref,lo))
    print("direct Ptolemy confirmed",m,ref,"full expansion terms",len(M),flush=True)
    F=list(map(rows,factors))
    status=Counter()
    maxd=maxstart=0
    weakest=None
    for s,G in enumerate(F):
        # LP only proposes a linear functional. Every pruning bound below
        # is evaluated and checked with exact integers.
        inequalities0=[]
        b0=[]
        for i,H in enumerate(F):
            if not m[i]: continue
            for x in H:
                inequalities0.append(list(x)+[-int(j==i) for j in range(9)])
                b0.append(0)
        for v,A in G.items():
            if len(A)!=1:
                status["nonmonomial projection"]+=1
                continue
            h,c0=next(iter(A.items()))
            if len(G)==1:
                status["pure translate"]+=1
                continue
            differences=[tuple(i-j for i,j in zip(x,v)) for x in G if x!=v]
            opt=linprog([-i for i in r]+list(m),
                        A_ub=inequalities0+[list(u)+[0]*9 for u in differences],
                        b_ub=b0+[-1]*len(differences),bounds=(None,None),method="highs")
            if not opt.success:
                status["no exposing functional found"]+=1
                continue
            f=[Fraction(float(a)).limit_denominator(10000) for a in opt.x[:10]]
            denom=lcm(*(a.denominator for a in f))
            f=tuple(int(a*denom) for a in f)
            cost={x:dot(v,f)-dot(x,f) for x in G if x!=v}
            assert min(cost.values())>0
            budget=sum(n*max(dot(x,f) for x in H) for n,H in zip(m,F))-dot(r,f)
            d=budget//min(cost.values())
            assert d>=0
            assert max(abs(i) for i in r)+d*max(abs(i) for u in differences for i in u)<rad//2
            # At row r+n*v suppress the common z^(n*h). For the j
            # exceptional summands of the added power, compute the whole
            # coefficient B_j(z)=[x^r] M (x^(-v)z^(-h)X-c0)^j.
            steps=[(encode(x)-encode(v),q-h,cost[x],c)
                   for x,H in G.items() if x!=v for q,c in H.items()]
            layer={(0,0,0):1}
            B=[]
            for j in range(d+1):
                poly=Counter()
                for (u,z,b),c in layer.items():
                    for q,a in Mrows.get(encode(r)-u,{}).items(): poly[q+z]+=a*c
                B.append(poly)
                if j==d: break
                out=defaultdict(int)
                for (u,z,b),c in layer.items():
                    for w,y,t,a in steps:
                        if b+t<=budget: out[u+w,z+y,b+t]+=a*c
                layer=out
            while not B[-1]: B.pop()
            d=len(B)-1
            maxd=max(maxd,d)
            qlo=min(min(P) for P in B if P)
            qhi=max(max(P) for P in B if P)
            polys=[[P[q]*c0**(d-j) for j,P in enumerate(B)] for q in range(qlo,qhi+1)]
            def value(n):
                weights=[comb(n,j) if j<=n else 0 for j in range(d+1)]
                return [dot(weights,p) for p in polys]
            @cache
            def diffs(n):
                a=value(n)
                return tuple(y*y-x*z for x,y,z in zip(a,a[1:],a[2:]))
            N=0
            while True:
                a=value(N)
                nz=[i for i,b in enumerate(a) if b]
                if min(a[min(nz):max(nz)+1])==0 or any(x<0 for x in diffs(N)):
                    print("FAIL: case",case,"added arc",arcs[s],"power",N,
                          "off-z exponents",tuple(i+N*j for i,j in zip(r,v)),
                          "qmin",qlo+N*h,"row",tuple(Fraction(x)*Fraction(c0)**(N-d) for x in a))
                    return False
                # Nonnegative forward differences through the exact
                # degree bound prove positivity for all larger n.
                if N>=d:
                    tab=[diffs(N+j) for j in range(2*d+1)]
                    ok=True
                    while tab:
                        if any(x<0 for x in tab[0]):
                            ok=False
                            break
                        tab=[tuple(b-a for a,b in zip(u,w)) for u,w in zip(tab,tab[1:])]
                    if ok: break
                N+=1
                assert N<500
            maxstart=max(maxstart,N)
            status["all extra powers certified"]+=1
            # Report the smallest finite limit for an interior ratio.
            for j in range(1,len(polys)-1):
                three=polys[j-1:j+2]
                if not all(any(p) for p in three): continue
                deg=[max(i for i,x in enumerate(p) if x) for p in three]
                if 2*deg[1]!=deg[0]+deg[2]: continue
                a,b,c=(Fraction(p[e],factorial(e)) for p,e in zip(three,deg))
                ratio=b*b/(a*c)
                if weakest is None or ratio<weakest[0]:
                    weakest=(ratio,arcs[s],v,h,qlo+j,three,c0,d)
    print("translation counts",dict(status),"max degree",maxd,"max Newton origin",maxstart,
          "minimum finite asymptotic midpoint ratio",weakest,flush=True)
    return True
start=monotonic()
for case in cases:
    if not experiment(case): break
print("seconds",round(monotonic()-start,2))
```
