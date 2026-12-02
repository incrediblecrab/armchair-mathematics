```python
from collections import Counter
from functools import cache
from itertools import product
from fractions import Fraction
import sympy as sp

# Classify all two-coloop seeds in the binary dim(K)=5, dim(Q)=4 family.
# Take the two independent thin coloops as 4,8. All other supported
# directions then lie in their complementary plane {0,1,2,3}.
def bits(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S -= b

@cache
def add(S,v):
    if (S >> v) & 1:
        return S
    return S | sum(1 << (i^v) for i in bits(S))

def span(xs):
    S = 1
    for v in xs:
        S = add(S,v)
    return S

@cache
def universe(d):
    N = 1 << (4+d)
    last = {1}
    allS = {1}
    for _ in range(4+d):
        last = {add(S,v) for S in last for v in range(1,N) if not ((S>>v)&1)}
        allS.update(last)
    ss = sorted(allS)
    return ss,{S:[T for T in ss if not (T & ~S)] for S in ss}

def dim(S):
    return S.bit_count().bit_length()-1

@cache
def gauss(n,k):
    return 1 if k==0 or k==n else gauss(n-1,k-1)+(gauss(n-1,k)<<k)

@cache
def inj(n,j):
    p=1
    for i in range(j):
        p *= (1<<n)-(1<<i)
    return p

@cache
def geometry(f,h,keep,d):
    w = 5-d
    ss,subs = universe(d)
    extras = range(0,16*(1<<d),16)
    fullC = {p|e for p in range(1,f+1) for e in extras}
    if keep:
        fullC.update(e for e in extras if e)
    fm = sum(1<<p for p in fullC)
    tm = sum(1<<p for p in (*range(f+1,f+h+1),4,8))
    ts = []
    for D in ss:
        for T in subs[D]:
            if span(bits((D&fm)|(T&tm))) == D:
                for k in range(w+1-dim(D)+dim(T)):
                    if k==0 or D&fm or keep:
                        ts.append((D,T,k))
    ts.sort(key=lambda z:dim(z[0])+z[2])
    ix = {z:i for i,z in enumerate(ts)}
    rows = []
    for D,T,k in ts:
        row=[]
        for E in subs[D]:
            X=E&T
            for Y in subs[X]:
                b = dim(X)-dim(Y)
                for a in range(k-b+1):
                    i = ix.get((E,Y,a))
                    if i is not None:
                        row.append((i,(gauss(k,a)*inj(k-a,b)) << ((k-a)*(dim(E)-dim(X)))))
        rows.append(row)
    return ts,rows

@cache
def corner(f,h,keep,L1,L2):
    vs = [v for L in (L1,L2) for v in L]
    d = max([0]+[v.bit_length()-4 for v in vs])
    ts,rows = geometry(f,h,keep,d)
    L,M = span(L1),span(L2)
    pool=[]; intern={}; done=[]; tops=[]
    for (D,T,k),row in zip(ts,rows):
        r=dim(D)+k
        gap=dim(L)-dim(L&T)
        states=[(int(bool(L1) and gap==0),r)]
        if gap==2:
            states.append((1,r+1))
        if L2:
            TM=T
            for v in L2:
                TM=add(TM,v)
            more=[]
            for b,rb in states:
                q = r+2-dim(M&T)+int(bool(b and L&~TM))-rb
                assert q in (0,1,2)
                more.append((b|(2 if q==0 else 0),rb))
                if q==2: more.append((b|2,rb+1))
            states=sorted(more,key=lambda z:z[1])
        here=[]
        done.append(here)
        for mask,r2 in states:
            counts=Counter()
            for j,mult in row:
                for old,q,i in done[j]:
                    if 0<q<r2 and not old&~mask:
                        counts[i]+=mult
            a=[1]+[0]*((1<<max(r2-1,0))-1)
            for i,mult in counts.items():
                q,flags=pool[i]
                off=1<<(q-1)
                for j,v in enumerate(flags):
                    a[off+j]+=mult*v
            key=(r2,tuple(a))
            i=intern.get(key)
            if i is None:
                i=intern[key]=len(pool)
                pool.append(key)
            here.append((mask,r2,i))
            if r2==9: tops.append(a)
    assert len(tops)==1
    b=tops[0]
    for j in range(8):
        for s in range(256):
            if s&(1<<j): b[s]-=b[s^(1<<j)]
    g=[0]*5
    for s in range(128):
        if not s&(s<<1): g[s.bit_count()]+=b[255^s]
    return tuple(g)

# Any two offsets in K span at most a plane. Enumerate their GL(K)
# classes in that plane, allowing shears U -> K zero on every thin
# direction. The two ordered full directions are equal or distinct.
def offset_reps(p,q,thin):
    reps=set()
    for x,y in product(range(4),repeat=2):
        orbit=[]
        for i,j in product((1,2,3),repeat=2):
            if i==j: continue
            B=(0,i,j,i^j)
            for u,v in product(range(4),repeat=2):
                s=(0,u,v,u^v)
                if any(s[c] for c in thin): continue
                orbit.append((B[x]^s[p],B[y]^s[q]))
        reps.add(min(orbit))
    return sorted(reps)

t,m,n=sp.symbols("t m n")
cuts=(Fraction(-1),Fraction(-1,4),Fraction(-1,32))
summary=Counter(); minima=[None]*3; unique=set(); outcome=Counter()
def sig(g):
    F=sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
    S=F.sqf_part()
    chain=S.sturm()
    def var(seq):
        a=[s for s in seq if s]
        return sum(x!=y for x,y in zip(a,a[1:]))
    return (F.degree(),S.degree(),
            var([sp.sign(P.LC())*(-1)**P.degree() for P in chain]),
            var([sp.sign(P.TC()) for P in chain]),
            var([sp.sign(P.LC()) for P in chain]))

for f,h in ((1,1),(1,2),(2,0),(2,1),(3,0)):
    for keep in (False,True):
        D0=corner(f,h,keep,(),())
        num=0; positives=0; slices=0
        for q in range(1,min(2,f)+1):
            for x,y in offset_reps(1,q,range(f+1,f+h+1)):
                for col in (4,8):
                    A=(1|(x<<4),4)
                    B=(q|(y<<4),col)
                    if A==B: continue
                    AX=corner(f,h,keep,A,())
                    BY=corner(f,h,keep,B,())
                    AB=corner(f,h,keep,A,B)
                    U=tuple(z-b for z,b in zip(AX,D0))
                    V=tuple(z-b for z,b in zip(BY,D0))
                    W=tuple(z-x1-y1+b for z,x1,y1,b in zip(AB,AX,BY,D0))
                    basis=(D0,U,V,W)
                    tag=(f,h,keep,A,B)
                    assert min(min(g[0],g[-1]) for g in basis)>0
                    unique.add((D0,*sorted((U,V)),W))
                    for j,c in enumerate(cuts):
                        z=min((-1,1,-1)[j]*sum(a*c**i for i,a in enumerate(g)) for g in basis)
                        minima[j]=z if minima[j] is None else min(z,minima[j])
                        if z<=0:
                            summary["common_cut_sign_misses"]+=1
                    e,dd,c,b,a=[sp.Poly(p+u*m+v*n+w*m*n,m,n,domain=sp.ZZ)
                                for p,u,v,w in zip(*basis)]
                    I=12*a*e-3*b*dd+c*c
                    J=72*a*c*e+9*b*c*dd-27*a*dd**2-27*b*b*e-2*c**3
                    disc=4*I**3-J**2
                    allpos=len(disc.terms())==49 and all(z>0 for z in disc.coeffs())
                    positives+=int(allpos)
                    if not allpos: print("non-positive disc tensor",tag,flush=True)
                    for M in (0,1,8,1024,10**9):
                        P=disc.eval(m,M)
                        ri=P.intervals(eps=sp.Rational(1,16),inf=0)
                        slices+=1
                        summary["nonnegative_disc_roots"]+=len(ri)
                        Ns={0,1,10**9}
                        for (lo,hi),_ in ri:
                            Ns.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
                        for N in Ns:
                            g=[p+M*u+N*v+M*N*w for p,u,v,w in zip(*basis)]
                            key=sig(tuple(g))
                            outcome[key]+=1
                            if key[2]-key[3]!=key[1]:
                                print("FAIL",tag,M,N,g,key,flush=True)
                            if P.eval(N)==0: summary["integer_discriminant_zeros"]+=1
                    if f==1 and h==2 and not keep and max(x,y)>=2:
                        print("independent-offset family",tag,"corners",D0,AX,BY,AB,flush=True)
                    num+=1
        print("plane seed",f,h,keep,"families",num,"positive 7x7 tensors",positives,
              "base",D0,flush=True)
        summary.update(families=num,positive_tensors=positives,slices=slices)
        geometry.cache_clear()
print("summary",dict(summary),"distinct up to m,n swap",len(unique))
print("squarefree Sturm",dict(outcome))
print("common cut signed minima",tuple(map(str,minima)))
```
