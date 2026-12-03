```python
from itertools import permutations
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import comb

# Four-bit truth tables, grouped by the entire homogeneous cubic part.
groups=defaultdict(list)
tab={}
sizes=[i.bit_count() for i in range(16)]
for t in range(65536):
    c=[(t>>i)&1 for i in range(16)]
    for bit in (1,2,4,8):
        for i in range(16):
            if i&bit: c[i]-=c[i^bit]
    if c[15]: continue
    sig=tuple(v for i,v in enumerate(c) if sizes[i]==3)
    groups[sig].append(t)
    h=tuple(sum(v for i,v in enumerate(c) if sizes[i]==k) for k in range(4))
    a=tuple(tuple(sum(v for i,v in enumerate(c) if i>>j&1 and sizes[i]==k)
                  for k in (1,2,3)) for j in range(4))
    tab[t]=(c,h,a,max((sizes[i] for i,v in enumerate(c) if v),default=0),sig)
print("labeled five-bit tables of degree <=3",sum(len(g)**2 for g in groups.values()))

# Normalize output to zero at zero. Permute the first four inputs to reduce
# the first cofactor; allow every compatible labeled second cofactor.
maps=[[sum(((i>>j)&1)<<pi[j] for j in range(4)) for i in range(16)]
      for pi in permutations(range(4))]
seen=set()
profiles=set()
for t,(c,h,a,d,sig) in tab.items():
    if t&1 or t in seen: continue
    for m in maps:
        seen.add(sum(((t>>i)&1)<<m[i] for i in range(16)))
    for u in groups[sig]:
        C,H,A,D,_=tab[u]
        degree=max(d,D,1+max((sizes[i] for i in range(16) if c[i]!=C[i]),default=-1))
        deriv=[(v[0],v[1]+w[0]-v[0],v[2]+w[1]-v[1]) for v,w in zip(a,A)]
        deriv.append(tuple(H[k]-h[k] for k in range(3)))
        deriv=tuple(sorted(v for v in deriv if any(v)))
        q=tuple(h[k]+(H[k-1]-h[k-1] if k else 0) for k in range(4))
        assert all((k+1)*q[k+1]==sum(v[k] for v in deriv) for k in range(3))
        profiles.add((degree,q,deriv))
print("distinct (actual degree,q,coordinate derivatives)",sorted(Counter(d for d,q,v in profiles).items()))

def hull(pts,x,N):
    H=[]
    for q,l in sorted(pts.items()):
        while len(H)>=2:
            a,b=H[-2]; c,e=H[-1]
            if (e-b)*(q-c)>(l-e)*(c-a): break
            H.pop()
        H.append((q,l))
    for (a,b),(c,e) in zip(H,H[1:]):
        if a<=x<=c: return F(b*(c-x)+e*(x-a),N*(c-a))

B=64; N=B**3; best={}
for j in range(1,33):
    rows=[{} for _ in range(4)]
    for d,q,v in profiles:
        Q=sum(q[k]*j**k*B**(3-k) for k in range(4))
        L=B*sum(abs(a*B**2+b*j*B+c*j*j) for a,b,c in v)
        for X in (Q,N-Q):
            rows[d][X]=max(rows[d].get(X,0),L)
    pts={}
    for d,row in enumerate(rows):
        for Q,L in row.items(): pts[Q]=max(pts.get(Q,0),L)
        gain=hull(pts,j*B**2,N)
        best[d]=max(best.get(d,(F(-1),0)),(gain,j))
        if gain**2>d: print("WIN",j,d,gain)
print("grid maxima, with bias numerators",best)

# Continuous separator on 0<=p<=1/2:
# 2*r*p*(1-p)+K*(1-2*p)*(q-p) >= 2*p*(1-p)*sum_i |deriv_i|.
# r=rn/den, K=kn/den. All input reflections already occur as truth tables.
# On a cell it suffices to check each Bernstein coefficient of the left
# against the sum of absolute Bernstein coefficients of the terms on the right.
def bern(a):
    return tuple(sum(a[i]*comb(j,i)*(192//(comb(4,i)*2**i)) for i in range(j+1)) for j in range(5))
def split(a):
    x=list(a); left=[]; right=[]
    for i in range(5):
        left.append(x[0]<<(4-i)); right.append(x[-1]<<(4-i))
        x=[v+w for v,w in zip(x,x[1:])]
    return tuple(left),tuple(reversed(right))
def check(cols,depth=0):
    ok=[v[0]>=sum(abs(b) for b in v[1:]) for v in zip(*cols)]
    if all(ok): return depth
    if not ok[0] or not ok[4] or depth==16: return -1
    lr=list(zip(*(split(col) for col in cols)))
    u=check(lr[0],depth+1)
    if u<0: return -1
    v=check(lr[1],depth+1)
    return -1 if v<0 else max(u,v)
for cap,rn,kn,den in [(2,7,10,5),(3,433,433,250)]:
    result=Counter(); first=None
    for d,q,vs in profiles:
        if d>cap: continue
        for e in (0,1):
            Q=list(q) if not e else [1-q[0],*[-v for v in q[1:]]]
            Q[1]-=1
            base=[0,2*rn,-2*rn,0,0]
            for i,v in enumerate(Q):
                base[i]+=kn*v
                base[i+1]-=2*kn*v
            cols=[bern(base)]
            for a,b,c in vs:
                cols.append(bern([0,2*den*a,2*den*(b-a),2*den*(c-b),-2*den*c]))
            k=check(cols)
            result[k]+=1
            if k<0 and first is None: first=(d,q,vs,e)
    print("continuous certificate",cap,"subdivision depths (-1 uncertified)",sorted(result.items()),"first unresolved",first)
```
