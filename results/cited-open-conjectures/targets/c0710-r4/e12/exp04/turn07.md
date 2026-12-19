```python
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd, prod, isqrt, lcm
from functools import cache
from time import monotonic
import numpy as np
from sympy import factorint

start=monotonic()
def sq(n):
    return n>=0 and isqrt(n)**2==n
def refl(S):
    return tuple(S[-1]-s for s in reversed(S))
@cache
def factors(n):
    return tuple((int(p),e) for p,e in factorint(n).items())
def sf(n):
    return prod(p for p,e in factors(n) if e%2)

# Find compact maps, retaining one orientation of each source.
edges=defaultdict(dict)
for L in range(5,57):
    ii=np.arange(1,L-3,dtype=np.int32)[:,None,None]
    ss=np.arange(2,L,dtype=np.int32)[None,None,:]
    for V in range(1,57):
        us=[u for u in range(V-56,57) if u not in (0,V)]
        uu=np.array(us,dtype=np.int32)[None,:,None]
        A=ii*L*(V-uu); B=uu*L-ii*V
        num=ss*V*uu*(L-ii); den=A+ss*B
        valid=(ss>ii)&(B!=0)&(den!=0)&(num%np.where(den!=0,den,1)==0)
        for ip,up in zip(*np.nonzero(valid.sum(axis=2)>=3)):
            i=int(ip)+1; U=us[up]
            c=F(i*L*(V-U),U*L-i*V)
            js=(np.flatnonzero(valid[ip,up])+2).tolist()
            ts={j:int(num[ip,up,j-2])//int(den[ip,up,j-2]) for j in js}
            for mid in combinations(js,3):
                S=(0,i,*mid,L)
                if S>refl(S) or gcd(*S)!=1: continue
                t=(0,U,*(ts[j] for j in mid),V)
                lo,hi=min(t),max(t)
                if hi-lo>56 or gcd(*t)!=1: continue
                if not sq(prod(c.numerator+s*c.denominator for s in S)): continue
                K=V*(c+L)/L; D=-K*c; E=K-lo
                if D<0: D=-D; E=hi-lo-E
                T=tuple(sorted(D/(c+s)+E for s in S))
                assert all(x.denominator==1 for x in T)
                edges[S][c]=(D,E,tuple(map(int,T)))
assert len(edges)==11683

# Sharp Coleman bound: for good p>4 and rank<=1, #C(Q)<=#C(F_p)+2.
# Six branch points and the two old infinities are already rational.
primes=(7,11,13,17,19,23,29,31)
QR={p:{i*i%p for i in range(1,p)} for p in primes}
short=[]
for S,C in edges.items():
    bounds=[]
    for p in primes:
        ss={s%p for s in S}
        if len(ss)<6: continue
        n=8+2*sum(prod(i+s for s in ss)%p in QR[p] for i in range(p))
        bounds.append((n+2,p))
    if not bounds: continue
    bound,p=min(bounds)
    gap=bound-(8+2*len(C))
    if 0<=gap<=4:
        short.append((gap,S[-1],S,bound,p))
short.sort()
candidates=[]
for gap,L,S,bound,p in short:
    X=set(edges[S])
    if gap:
        for b in range(1,11):
            for a in range(-48,49):
                if gcd(a,b)!=1 or -F(a,b) in S: continue
                if sq(prod(a+b*s for s in S)): X.add(F(a,b))
    if 8+2*len(X)==bound:
        candidates.append((S,bound,p,X))
print("compact sources",len(edges),"within four of Coleman bound",len(short),
      "attain bound before rank check",len(candidates),flush=True)

# Global split 2-descent on monic odd model. Only bad primes and -1
# can occur in the five squareclasses, whose product is a square.
# Each local Kummer image is isotropic: pairing with ANY actual local
# divisor gives a necessary constraint, even if sampling is incomplete.
def put(basis,w):
    while w:
        j=w.bit_length()-1
        if j not in basis:
            basis[j]=w
            return
        w^=basis[j]

def vc(n,p):
    assert n
    v=0
    while n%p==0: n//=p; v+=1
    return v,n
def cl(n,p):
    if p==0: return int(n<0)
    v,u=vc(n,p)
    if p==2:
        return (v&1)|(((u-1)//2&1)<<1)|(((u*u-1)//8&1)<<2)
    return (v&1)|(int(pow(u%p,(p-1)//2,p)!=1)<<1)
def hil(a,b,p):
    if not p: return a&b
    if p==2:
        return (((a>>1)&(b>>1))^(a&(b>>2))^((a>>2)&b))&1
    return ((a&b&((p-1)//2))^(a&(b>>1))^((a>>1)&b))&1

def qmul(x,y):
    a,b=x; c,d=y
    return a*c-b*d,a*d+b*c-b*d
qrs8={(a%8,b%8) for i in range(8) for j in range(8)
      for a,b in [qmul((i,j),(i,j))]}

def local(R,p):
    I={}; width=1 if not p else 3 if p==2 else 2
    full=2 if not p else 6 if p==2 else 4
    def ins(d):
        w=sum(cl(n,p)<<(width*i) for i,n in enumerate(d))
        put(I,w)
    for i,r in enumerate(R):
        d=[r-e for e in R]; d[i]=prod(t for t in d if t); ins(d)
    if p and len(I)<full:
        def tryx(d):
            if all(d) and not cl(prod(d),p): ins(d)
        M=max(vc(b-a,p)[0] for a,b in combinations(R,2))
        if p==2:
            for u in (1,3,5,7): tryx([u-4*e for e in R])
        for k in range(M+(4 if p==2 else 2)):
            if len(I)==full: break
            for r in R:
                for u in (range(1,16,2) if p==2 else range(1,p)):
                    tryx([r+u*p**k-e for e in R])
                    if len(I)==full: break
                if len(I)==full: break
        if p==2 and len(I)<full:
            # Traces of points over Q_2(theta), theta^2+theta+1=0.
            for k in range(M+3):
                if len(I)==full: break
                for r in R:
                    if len(I)==full: break
                    for a in range(8):
                        for b in (1,2,3,4,5,6,7):
                            z=[(r+2**k*a-e,2**k*b) for e in R]
                            v=(1,0)
                            for zz in z: v=qmul(v,zz)
                            n=0
                            while not(v[0]%2 or v[1]%2):
                                n+=1; v=(v[0]//2,v[1]//2)
                            if n%2==0 and (v[0]%8,v[1]%8) in qrs8:
                                ins([a0*a0-a0*b0+b0*b0 for a0,b0 in z])
                            if len(I)==full: break
                        if len(I)==full: break
                    if len(I)==full: break
    assert len(I)<=full
    return [tuple((w>>(i*width))%2**width for i in range(5)) for w in I.values()]

def descent(S):
    P=prod(S[1:]); L=lcm(*S[1:]); K=L*sf(P*L)
    raw=sorted(-K//s for s in S[1:])
    G=gcd(*(r-raw[0] for r in raw))
    R=tuple((r-raw[0])//(G//sf(G)) for r in raw)
    bad=sorted({2}|{p for a,b in combinations(R,2) for p,e in factors(b-a)})
    gens=[-1]+bad; n=4*len(gens)
    rows={}; evidence=[]
    for p in [0]+bad:
        I=local(R,p)
        gs=[cl(g,p) for g in gens]
        for w in I:
            v=sum(hil(a,w[i]^w[4],p)<<(i*len(gens)+j)
                  for i in range(4) for j,a in enumerate(gs))
            put(rows,v)
        evidence.append((p,len(I),len(rows)))
    bound=n-len(rows)-4
    assert bound>=0
    return bound,(K,R,n,evidence)

candidates.sort(key=lambda t:(len({p for a,b in combinations(t[0],2)
                                    for p,e in factors(b-a)}),t[0][-1],t[0]))
hist=Counter(); source_ok=0; targets=set(); masks=set(); scores=Counter()
records=[]; best=None; attempts=0
for S,bound,p,X in candidates:
    if monotonic()-start>257: break
    rank,ev=descent(S); hist[rank]+=1; attempts+=1
    if rank>1: continue
    source_ok+=1
    allX=X|{-F(s) for s in S}
    assert 2*len(X)+8==bound
    for c,(D,E,T) in edges[S].items():
        Z={D/(x-c)-E for x in allX if x!=c}|{-E}
        assert len(Z)==len(allX) and all(sq(prod(z.numerator+t*z.denominator for t in T)) for z in Z)
        targets.add(min(T,refl(T)))
        for b in range(1,56//max(T)+1):
            for g in (b,-b):
                hs=range(-min(0,g*max(T)),57-max(0,g*max(T)))
                for h in hs: masks.add(tuple(sorted(h+g*t for t in T)))
                for z in Z:
                    V=g*z; A,B=V.numerator,V.denominator
                    vals=[A+B*g*t for t in T]; v=max(vals)
                    if v<=0 or not all(sq(n*v) for n in vals): continue
                    d=sf(v)
                    for h in hs:
                        a,q=d*(A-B*h),d*B
                        hits=tuple(i for i in range(57) if sq(a+q*i))
                        assert all(h+g*t in hits for t in T)
                        scores[len(hits)]+=1
                        if best is None or len(hits)>best[0]:
                            best=(len(hits),a,q,hits,S,str(c),T,str(z),g,h)
        if len(records)<5 and min(T,refl(T))!=S:
            records.append((S,sorted(map(str,X)),p,bound,rank,ev,str(c),str(D),str(E),T,sorted(map(str,Z))))
print("attempts",attempts,"rank upper bounds",dict(sorted(hist.items())),
      "Coleman-complete source shapes",source_ok,
      "distinct certified targets up to reflection",len(targets),
      "distinct length-57 placements",len(masks),"six-hit scores",dict(scores),"best",best)
for row in records:
    print("S,finite nonbranch x,p,Coleman bound,rank bound,(K,odd roots,columns,local ranks),c,D,E,T,Z:",row)
```
