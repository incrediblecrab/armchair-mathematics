```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import accumulate, product
from math import comb, prod
import sympy as sp

# A type (h,d,delta) has h-dimensional radical and a nonsingular
# d-dimensional quotient of determinant square class delta in {+1,-1}.
@lru_cache(None)
def gaussian(n,k,s):
    if k==0 or k==n:
        return 1
    return gaussian(n-1,k,s)+s**(n-k)*gaussian(n-1,k-1,s)

def div(a,b):
    v,w=divmod(a,b)
    assert w==0
    return v

def chars(d):
    return (1,-1) if d else (1,)

@lru_cache(None)
def orth(d,delta,s):
    assert delta in chars(d)
    if d==0: return 1
    v=d//2
    if d%2:
        return 2*s**(v*v)*prod(s**(2*i)-1 for i in range(1,v+1))
    eta=(-1)**((s-1)//2)
    return 2*s**(v*(v-1))*(s**v-eta**v*delta)*prod(s**(2*i)-1 for i in range(1,v))

def iso_lines(d,delta,s):
    if d==0: return 0
    n=(s**(d-1)-1)//(s-1)
    if d%2==0:
        n+=(-1)**(((s-1)//2)*(d//2))*delta*s**(d//2-1)
    return n

@lru_cache(None)
def subtypes(h,d,delta,s):
    eta=(-1)**((s-1)//2)
    counts=Counter()
    numJ=1
    for i in range(d//2+1):
        m=d-2*i
        tau=delta*eta**i
        if not numJ: break
        for e in range(m+1):
            for sig in chars(e):
                if tau*sig not in chars(m-e): continue
                # Choose the radical J of the subspace in the quotient,
                # then a nonsingular e-space in J-perp / J.
                n=numJ*div(orth(m,tau,s),orth(e,sig,s)*orth(m-e,tau*sig,s))
                for a in range(h+1):
                    counts[a+i,e,sig]+=gaussian(h,a,s)*s**((h-a)*(e+i))*n
        if i<d//2:
            numJ=div(numJ*iso_lines(m,tau,s),(s**(i+1)-1)//(s-1))
    bydim=Counter()
    for (a,e,sig),v in counts.items(): bydim[a+e]+=v
    assert all(bydim[k]==gaussian(h+d,k,s) for k in range(h+d+1))
    return counts

@lru_cache(None)
def restriction(h,d,delta,s,mask):
    # Bits 1,2,4 select isotropic, square-norm, nonsquare-norm points.
    if not h+d: return 0,(1,)
    C=subtypes(h,d,delta,s)
    N=sum(C.get(key,0) for j,key in enumerate(((1,0,1),(0,1,1),(0,1,-1))) if mask>>j&1)
    children=[(k,v) for k,v in C.items() if k[0]+k[1]<h+d]
    data=[(k,v,*restriction(*k,s,mask)) for k,v in children]
    if any(k[0]+k[1]==h+d-1 and n==N for k,v,n,f in data):
        return N,None
    F=[0]*(1<<(h+d-1))
    F[0]=1
    for (a,e,sig),v,n,f in data:
        if not a+e or f is None: continue
        b=1<<(a+e-1)
        for k,c in enumerate(f): F[b+k]+=v*c
    return N,tuple(F)

def explicit3(delta,mask):
    def normvec(x):
        return next((v for v in x if v),0)==1
    P=[x for x in product(range(3),repeat=4) if normvec(x)]
    E=sum(1<<j for j,x in enumerate(P)
          if mask & (1,2,4)[(sum(c*c for c in x[:3])+delta*x[3]**2)%3])
    spans={(1<<len(P))-1}
    for y in P:
        H=sum(1<<j for j,x in enumerate(P) if sum(a*b for a,b in zip(x,y))%3==0)
        spans.update([F&H for F in spans])
    rank={F& E:0 for F in spans}
    for F in sorted(spans,key=int.bit_count,reverse=True):
        rank[F&E]={0:0,1:1,4:2,13:3,40:4}[F.bit_count()]
    flags={}
    for F in sorted(rank,key=rank.get):
        r=rank[F]
        if not r:
            flags[F]=(1,)
            continue
        f=[0]*(1<<(r-1))
        f[0]=1
        for U,g in flags.items():
            if U and not U&~F:
                b=1<<(rank[U]-1)
                for k,v in enumerate(g): f[b+k]+=v
        flags[F]=tuple(f)
    return E.bit_count(),flags[E]

for delta in (1,-1):
    for mask in range(1,7):
        assert explicit3(delta,mask)==restriction(0,4,delta,3,mask)
print("All 12 split/nonsplit rank-4 ternary restrictions agree with direct subspace enumeration.",flush=True)

@lru_cache(None)
def transfer(r):
    L=[[Counter() for _ in range(r+1)] for _ in range(r//2+1)]
    for T in range(1<<(r-1)):
        if T & (T<<1): continue
        D=((1<<r)-1)^T
        I=D
        while True:
            ends=[0]+[k for k in range(1,r+1) if I>>(k-1)&1]+[r+1]
            gaps=[b-a for a,b in zip(ends,ends[1:])]
            for j,start in enumerate(ends[:-1]):
                e=gaps[:]
                e[j]-=1
                P=list(accumulate(v for v in e if v))
                K=sum(1<<(v-1) for v in P[:-1])
                L[T.bit_count()][start][K]+=(-1)**((D^I).bit_count())
            if not I: break
            I=(I-1)&D
    return [[[(k,c) for k,c in col.items() if c] for col in row] for row in L]

def polys(f,r):
    return [[sum(c*f[k] for k,c in col) for col in row] for row in transfer(r)]

def cert(G,s):
    d=len(G)-1
    r=len(G[0])-1
    V=[[sum(comb(k,j)*s**(k-j)*p[k] for k in range(j,r+1)) for j in range(r+1)] for p in G]
    def good(A,sgn):
        return sgn*A[0]>0 and sgn*A[-1]>0 and all(sgn*c>=0 for c in A)
    if not all(good(V[i],1) for i in (0,-1)): return None
    cols=list(zip(*V))
    for den in (8,64):
        out=[]
        for e in range(-12,s.bit_length()+8):
            for m in range(den,2*den):
                z=Fraction(-m*2**max(e,0),den*2**max(-e,0))
                a,b=z.numerator,z.denominator
                weights=[a**i*b**(d-i) for i in range(d+1)]
                if good([sum(v*w for v,w in zip(col,weights)) for col in cols],(-1)**(1+len(out))):
                    out.append(z)
                    if len(out)==d-1: return tuple(out)
    return None

def evalp(p,q):
    if q is None: return p[-1]
    return sum(c*q**i for i,c in enumerate(p))

fields=(3,5,7,9,13,17,31,81,257,65537)
t=sp.symbols('t')
for r in (4,6,8):
    stats=Counter()
    best={}
    misses=[]
    bad=[]
    for s in fields:
        seen=set()
        for d in range(1,r+1):
            for delta in chars(d):
                for mask in range(1,7):
                    N,f=restriction(r-d,d,delta,s,mask)
                    if f is None or f[1<<(r-2)]==comb(N,r-1): continue
                    stats['nonuniform_spanning_choices']+=1
                    if f in seen: continue
                    seen.add(f)
                    G=polys(f,r)
                    stats['field_and_flag_pairs']+=1
                    cuts=cert(G,s)
                    label=(s,r-d,d,delta,mask)
                    if cuts:
                        stats['all_q_and_limit']+=1
                    else:
                        misses.append(label)
                        for q in (s,s**2,s**4,s**8,None):
                            g=[evalp(p,q) for p in G]
                            rootcount=int(sp.Poly.from_list(g[::-1],gens=t).count_roots(-sp.oo,0))
                            if rootcount!=r//2: bad.append((label,q,g,rootcount))
                    for key,q in [('finite',s),('limit',None)]:
                        g=[evalp(p,q) for p in G]
                        n=r//2
                        for i in range(1,n):
                            ratio=Fraction(g[i-1]*g[i+1]*comb(n,i)**2,
                                           g[i]**2*comb(n,i-1)*comb(n,i+1))
                            if key not in best or ratio>best[key][0]:
                                best[key]=(ratio,label,i)
                    if s==3 and d==r and delta==-1 and mask==1:
                        print("sample elliptic/hyperbolic according to determinant, r",r,
                              "s",s,"det",-1,"N",N,"gamma(q=3)",[evalp(p,3) for p in G],
                              "limit",[p[-1] for p in G],"all-q cuts",cuts,flush=True)
    print("r",r,dict(stats),"missing all-q certificates",len(misses),misses[:4],
          "exact count failures",bad[:2],flush=True)
    for key,(u,label,i) in best.items():
        print(key,"largest reciprocal Newton ratio in exact interval [a/10^6,(a+1)/10^6), a=",
              (u*10**6).__floor__(),"at (s,h,d,delta,mask), i:",label,i,flush=True)
```
