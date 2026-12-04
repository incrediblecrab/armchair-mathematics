```python
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt
from sympy import factorint, primerange

# Rebuild four-index cuts independently; use only certified cuts. Keep the
# count in [0,56] separate from the count of primitive shape representatives.
targets = [(0,2,9,10,27,34),(0,3,5,27,30,35),(0,10,15,18,25,42),
           (0,16,17,18,25,50),(0,18,25,26,27,50)]
@lru_cache(None)
def primesof(n):
    return tuple(map(int,factorint(abs(n))))
@lru_cache(None)
def signed_divs(b):
    v=[1]
    for p in primesof(b): v += [p*x for x in v]
    return tuple(sorted(v+[-x for x in v]))
def passes(d,a,f,p):
    # A rejected disk is uniform by congruence; reaching the depth cutoff
    # retains the class and therefore cannot produce a false rank bound.
    def chart(c,b,ts):
        def disk(t,m):
            n=(c*t*t+a)*t*t+b
            if n==0: return True
            v=0; u=n
            while u%p==0: u//=p; v+=1
            if v%2==0 and (u%8==1 if p==2 else pow(u%p,(p-1)//2,p)==1):
                return True
            if m >= p**(v+(3 if p==2 else 1)): return False
            der=2*t*(2*c*t*t+a)
            if der:
                k=0
                while der%p==0: der//=p; k+=1
                if v>2*k: return True
            if m>=p**(12 if p==2 else 5): return True
            return any(disk(t+j*m,m*p) for j in range(p))
        return any(disk(t,p) for t in ts)
    return chart(d,f,range(p)) or chart(f,d,[0])
@lru_cache(None)
def image(a,b):
    ps=primesof(2*b*(a*a-4*b))
    out=[]
    for d in signed_divs(b):
        f=b//d
        if d<0 and f<0 and (a<=0 or a*a<4*b): continue
        if all(passes(d,a,f,p) for p in ps): out.append(d)
    return tuple(out)
def norm(s):
    v=tuple(i-s[0] for i in s)
    g=gcd(*v)
    return tuple(i//g for i in v)
def sq(z):
    return z>=0 and isqrt(z)**2==z
def realized(s,t):
    n,k=t.numerator,t.denominator
    c=next(k*i-n for i in s if k*i!=n)
    return all(sq(c*(k*i-n)) for i in s)
def add(P,Q,roots):
    if P is None: return Q
    if Q is None: return P
    x,y=P; w,v=Q
    if x==w and y==-v: return None
    K=sum(i*j for i,j in combinations(roots,2))
    m=(3*x*x-2*sum(roots)*x+K)/(2*y) if x==w else (v-y)/(w-x)
    xx=m*m+sum(roots)-x-w
    return xx,m*(x-xx)-y
gps=list(map(int,primerange(3,180)))
qr={p:{i*i%p for i in range(1,p)} for p in gps}
def tors_bound(roots):
    a,b,c=roots; T=0
    for p in gps:
        if (a-b)*(b-c)*(a-c)%p==0: continue
        n=1
        for x in range(p):
            k=(x-a)*(x-b)*(x-c)%p
            n+=1 if k==0 else 2 if k in qr[p] else 0
        T=gcd(T,n)
        if T==8: break
    return T
def classify(s):
    _,i,j,k=s
    roots=tuple(map(F,(-j*k,-i*k,-i*j)))
    P=F(0),F(i*j*k)
    T2=[None]+[(x,F(0)) for x in roots]
    tors=set(T2+[add(P,Q,roots) for Q in T2])
    assert len(tors)==8 and add(P,P,roots) in T2
    best=10**9
    for ix,r in enumerate(map(int,roots)):
        v,w=[int(x)-r for z,x in enumerate(roots) if z!=ix]
        a,b=-v-w,v*w
        L=image(a,b); M=image(-2*a,a*a-4*b)
        best=min(best,len(L)*len(M))
        if best==4: break
    if best!=4: return "rank bound "+str(best)
    T=tors_bound(list(map(int,roots)))
    if T!=8: return "torsion bound "+str(T)
    ts={F(0)}|{-F(i*j*k)/pt[0] for pt in tors if pt and pt[0]}
    return "realized" if any(realized(s,t) for t in ts) else "excluded"
cuts=set(); counts=Counter(); embeddings=Counter()
for k in range(3,57):
    for i in range(1,(k+1)//2):
        j=k-i
        if gcd(i,j)!=1: continue
        s=(0,i,j,k)
        status=classify(s)
        counts[status]+=1
        embeddings[status]+=sum(57-k*g for g in range(1,56//k+1))
        if status=="excluded": cuts.add(s)
print("Symmetric four-index census: status, primitive shapes, translated/dilated cuts")
for key in sorted(counts): print(key,counts[key],embeddings[key])
print("Old reported four-cut count:",9119)
print("Certified four-cut overlap internal to each rank-zero reciprocal seed:")
for s in targets:
    print(s,[(v,norm(v)) for v in combinations(s,4) if norm(v) in cuts])
print("Certified primitive four-cut names encoded (span, smaller interior index):")
print(sorted((k,i) for _,i,j,k in cuts))
```
