```python
from math import comb, lcm, factorial
from functools import cache
from fractions import Fraction
from collections import Counter
from itertools import groupby

X = 1 << 92
assert (1 << 20) * factorial(20) < X
C = [(-1)**j * ((X**(j+1)-1)//(X-1)) for j in range(21)]
A = [(-X)**j for j in range(21)]
DB = [1]
for q in range(1,21):
    DB.append(-sum(comb(q,k)*C[q-k]*DB[k] for k in range(q)))

@cache
def layer(P,q):
    if not P or P[-1][1] == 0:
        return (DB[q],)
    m,s = P[-1]
    lo = [0]*s
    for k in range(min(m,s-1)+1):
        v = layer(P[:-1],q+k)
        b = comb(m,k)
        for j in range(min(len(v),s-k)):
            lo[j+k] += b*v[j]
    top = -sum(v*C[s-j] for j,v in enumerate(lo))
    for k in range(q):
        v = layer(P,k)
        top -= comb(q,k)*sum(z*C[s+q-j-k] for j,z in enumerate(v))
    return (*lo,top)

def nested_gamma(n,a,b,c):
    P = ((n-c,n-c-1),(c-b,n-b-2),(b-a,n-a-3),(a,n-5))
    v = layer(P,0)
    r = n-5
    h = sum(v[j]*(A[r-j]-C[r-j]) for j in range(r))
    coeff = []
    for _ in range(r):
        h,z = divmod(h,X)
        coeff.append(z)
    assert h == 0 and coeff == coeff[::-1] and coeff[0] > 0
    g = []
    for k in range((r-1)//2+1):
        g.append(coeff[k]-sum(z*comb(r-1-2*i,k-i) for i,z in enumerate(g)))
    return tuple(g)

def primal_flags(n,a,b,c):
    caps, ends, groups = (2,3,4),(a,b,c,n),(a,b-a,c-b,n-c)
    cnt = Counter()
    def visit(t,path,ways):
        if len(path)==4:
            cnt[path[1:]] += ways
            return
        tight = max((i for i in range(3) if sum(t[:i+1])==caps[i]),default=-1)
        for j in range(tight+1,4):
            avail = groups[j]-t[j]
            if not avail: continue
            u = t.copy()
            u[j] += 1
            last = max((i for i in range(3) if sum(u[:i+1])==caps[i]),default=-1)
            size = (ends[last] if last>=0 else 0)+sum(u[last+1:])
            visit(u,(*path,size),ways*avail)
    visit([0]*4,(),1)
    for (i,j,k),v in cnt.copy().items():
        den = (i-1)*(j-i)*(k-j)
        assert v%den == 0
        cnt[i,j,k] = v//den
    return cnt

def calibration(n):
    w={}
    for a in range(2,n-2):
        for b in range(a+1,n-1):
            for c in range(b+1,n):
                key=(a,b,c)
                g=list(nested_gamma(n,*key))
                counts=primal_flags(n,*key)
                pivot=counts.pop(key)
                for k,v in counts.items():
                    for j,z in enumerate(w[k]):
                        g[j]-=v*z
                w[key]=tuple(Fraction(z,pivot) for z in g)
    den=lcm(*(z.denominator for v in w.values() for z in v))
    layer.cache_clear()
    return den,{k:tuple(int(den*z) for z in v) for k,v in w.items()}

@cache
def parts(s, low=1):
    if s==0: return ((),)
    return tuple((i,)+p for i in range(low,s+1) for p in parts(s-i,i))

def pencil_bound(n,V):
    worst=None
    for a in range(2,n-2):
        m=n-a
        cost={}
        for u in range(1,m-1):
            b=a+u
            z=[0]+[V[a,b,b+v] for v in range(1,m-u)]
            for j in range(2,m-u):
                z[j]=min(z[j],min(z[j-k]+z[k] for k in range(1,j//2+1)))
            cost[u]=min(z[k]+z[m-u-k] for k in range(1,(m-u)//2+1))
        value,P=min((sum(cost[i] for i in pp),pp) for pp in parts(m) if len(pp)>=3)
        if worst is None or value<worst[0]:
            worst=(value,a,P)
    return worst

grid=sorted({Fraction(k,4)*Fraction(2)**e for e in range(-23,6) for k in (4,5,6,7)})
for n in range(10,21):
    den,W=calibration(n)
    d=len(W[2,3,4])-1
    by=[]
    for q in grid:
        f=tuple((-q.numerator)**i*q.denominator**(d-i) for i in range(d+1))
        V={k:sum(z*y for z,y in zip(row,f)) for k,row in W.items()}
        u=V[2,3,4]
        if not u: continue
        s=1 if u>0 else -1
        if s<0: V={k:-z for k,z in V.items()}
        val,a,P=pencil_bound(n,V)
        by.append((s,q,Fraction(val,abs(u)),a,P,min(V.values())>0))
    groups=[list(v) for _,v in groupby(by,key=lambda t:t[0])]
    print("n",n,"degree",d,"sign runs",len(groups),"den",den,flush=True)
    for j,g in enumerate(groups[1:-1],1):
        good=[v for v in g if v[2]>0]
        if good:
            v=min(good,key=lambda t:(t[1].numerator.bit_length()+t[1].denominator.bit_length(),-t[2]))
        else:
            v=max(g,key=lambda t:t[2])
        print(" gap",j,"separator",-v[1],"signed pencil lower bound / |uniform flag|",v[2],
              "at",v[3:5],"pencil/individual grid passes",len(good),sum(t[-1] for t in g))
    lead=pencil_bound(n,{k:v[-1] for k,v in W.items()})
    print(" leading pencil lower bound (scaled)",lead,flush=True)
```
