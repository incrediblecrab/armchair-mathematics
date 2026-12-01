```python
from functools import lru_cache as memo
from collections import Counter
from math import comb
import networkx as nx

# All coordinate hyperplanes, and x_i = g*x_j on graph edges (g^q=1).
@memo(None)
def flats(n,E):
    adj=[0]*n
    for i,j in E:
        adj[i]|=1<<j; adj[j]|=1<<i
    adjset=[0]*(1<<n)
    for B in range(1,1<<n):
        u=B&-B;adjset[B]=adjset[B^u]|adj[u.bit_length()-1]
    @memo(None)
    def parts(B):
        if not B:return [()]
        b=B&-B; A=B; out=[]
        while A:
            if A&b:
                reach=b
                while (v:=reach|(A&adjset[reach]))!=reach:reach=v
                if reach==A:out.extend((A,)+p for p in parts(B^A))
            A=(A-1)&B
        return out
    counts=Counter()
    for B in range(1,1<<n):
        for P in parts(B):
            k=len(P)
            if k==n:continue
            F=tuple((i,j) for i in range(k) for j in range(i+1,k) if adjset[P[i]]&P[j])
            counts[(k,F,B.bit_count()-k)]+=1
    return counts

@memo(None)
def C(j):
    return [(-1)**i*comb(j-i,i) for i in range(j//2+1)]

# Return gamma coefficients as polynomials in q (ascending order in both).
@memo(None)
def G(n,E,r):
    a=[[(-1)**(r+1)*v]+[0]*(r-1) for v in C(r-1)]
    for (k,F,s),mult in flats(n,E).items():
        j=n-k
        if j>=r:continue
        f=(-1)**(j+1)*mult
        for i,b in enumerate(G(k,F,r-j)):
            for h,c in enumerate(C(j)):
                row=a[h+i];w=f*c
                for l,z in enumerate(b):row[l+s]+=w*z
    return tuple(tuple(b) for b in a)

def evalp(p,q):
    a=0
    for v in reversed(p):a=q*a+v
    return a
def disc(g):
    a,b,c,*d=g
    if not d:return b*b-4*a*c
    d=d[0]
    return (b*c)**2-4*a*c**3-4*d*b**3-27*(a*d)**2+18*a*b*c*d
def diffcert(p,r):
    deg=(2 if r<=6 else 4)*(r-1)
    vals=[disc([evalp(b,q) for b in p]) for q in range(1,deg+2)]
    first=[]
    while vals:
        first.append(vals[0]);vals=[b-a for a,b in zip(vals,vals[1:])]
    q=1
    while first[0]>0 and min(first)<0 and q<100:
        first=[x+y for x,y in zip(first,first[1:])]+first[-1:];q+=1
    if first[0]<=0 or min(first)<0:print("inspect",q,first);return None
    return q
num=0
for n in (5,6,7):
    starts=Counter()
    for X in nx.graph_atlas_g():
        if len(X)!=n:continue
        E=tuple(sorted((min(a,b),max(a,b)) for a,b in X.edges()))
        for r in range(5,n+1):
            p=G(n,E,r); t=diffcert(p,r)
            if t is None:print(n,E,r,p);raise SystemExit
            starts[t]+=1;num+=1
    print(n,starts,flush=True)
print("families",num)
```


