```python
from math import comb, gcd, isqrt
from collections import Counter
from functools import lru_cache
from time import monotonic

ns = [8205,8213,8200,8199,8202,8212,8201,8204,8198,8194,8196,8203,
      8215,8195,8197,8217,8206,8214,8216,8207,8225,8224,8241,8226,
      8240,8227,8250,8228,8229,8251,8249,8255,8248,8254,8267,8246]
P = [p for p in range(3,max(ns)+1,2) if all(p%d for d in range(3,isqrt(p)+1,2))]

# An unrestricted exact solver: four signed integer residuals, not an
# independent solve for each parity sector. Each class can be 0 or 1.
@lru_cache(maxsize=256)
def patterns(weights,p):
    vals=[0]
    for w in weights:
        vals += [(v+w)%p for v in vals]
    good=[i for i,v in enumerate(vals) if v==0]
    col=[sum(((i>>j)&1)<<t for t,i in enumerate(good)) for j in range(len(weights))]
    return [(i,j) for i in range(len(col)) for j in range(i) if col[i]==col[j]]

def components(n):
    par=list(range(n+1))
    def root(k):
        while par[k]!=k:
            par[k]=par[par[k]];k=par[k]
        return k
    rows=[]
    for p in P:
        if p>n:break
        r,h=divmod(n,p)
        if h>3 or r>13:continue
        for u in range(h+1):
            rows.append((p,[(b*p+u,(-1)**b*comb(r,b)%p) for b in range(r+1)]))
    while True:
        changed=False
        for p,row in rows:
            c=Counter()
            for k,w in row:c[root(k)]+=w
            it=[(v,w%p) for v,w in c.items() if w%p]
            for i,j in patterns(tuple(w for v,w in it),p):
                x,y=root(it[i][0]),root(it[j][0])
                if x!=y:par[max(x,y)]=min(x,y);changed=True
        if not changed:break
    return [root(k) for k in range(n+1)]

def certificate(n,S):
    w=[(-1)**k*comb(n,k) for k in S]
    for j in range(n+1):
        m=sum(c*k**j for c,k in zip(w,S))
        if m:return j,m
    raise AssertionError("nonconstant candidate with no nonzero moment")

def search(n,seconds,perbranch):
    R=components(n)
    groups={}
    for k,v in enumerate(R):
        if v!=0:groups.setdefault(v,[]).append(k)
    group=sorted(groups.values(),key=lambda g:(min(min(k,n-k) for k in g),min(g)))
    m=len(group);N=n-3
    # The four rows are the four shifted order-(n-3) differences.
    b=[1]
    for k in range(N):b.append(-b[-1]*(N-k)//(k+1))
    col=[tuple(sum(b[k-s] for k in g if 0<=k-s<=N) for s in range(4)) for g in group]
    zero=(0,)*4
    lower=[zero]*(m+1);upper=lower.copy();div=lower.copy()
    for i in reversed(range(m)):
        c=col[i]
        lower[i]=tuple(a+min(0,v) for a,v in zip(lower[i+1],c))
        upper[i]=tuple(a+max(0,v) for a,v in zip(upper[i+1],c))
        div[i]=tuple(gcd(a,v) for a,v in zip(div[i+1],c))
    stop=monotonic()+seconds
    excluded=unknown=untouched=nodes=leaves=0
    proof_by_radius=Counter()
    for first in reversed(range(m)):
        if monotonic()>=stop:
            untouched=first+1;break
        # Branches are disjoint and cover every nonconstant profile with F(0)=0.
        path=1<<first
        st=[(first+1,tuple(-v for v in col[first]),path)]
        used=0
        while st and used<perbranch:
            i,t,mask=st.pop();used+=1
            if any(y<l or y>h or (g and y%g)
                   for y,l,h,g in zip(t,lower[i],upper[i],div[i])):continue
            if i==m:
                leaves+=1
                S=sorted(k for j,g in enumerate(group) if mask>>j&1 for k in g)
                j,M=certificate(n,S)
                assert j>=4 and S and 0 not in S
                return ("COUNTEREXAMPLE",n,S,j,M)
            st.append((i+1,tuple(y-v for y,v in zip(t,col[i])),mask|(1<<i)))
            st.append((i+1,t,mask))
        nodes+=used
        if st:unknown+=1
        else:
            excluded+=1
            proof_by_radius[min(min(k,n-k) for k in group[first])]+=1
    assert excluded+unknown+untouched==m
    return (n,m,excluded,unknown,untouched,nodes,leaves,
            min(proof_by_radius,default=None),max(proof_by_radius,default=None))

# Compare the entire unrestricted search with literal moment enumeration.
from itertools import product
for n in (7,9,11,14,15):
    brute=any(any(v) and all(sum((-1)**k*comb(n,k)*k**j*f
                                  for k,f in enumerate(v,1))==0 for j in range(4))
              for v in product((0,1),repeat=n))
    result=search(n,10,1<<n)
    assert (result[0]=="COUNTEREXAMPLE")==brute and (brute or result[3:5]==(0,0))

print("(n,free classes,proved-empty first-class branches,node-limited,not started,"
      "nodes,integer solutions,smallest/largest excluded radius)",flush=True)
rows=[]
for n in ns:
    r=search(n,3.8,1800)
    print(r,flush=True)
    if r[0]=="COUNTEREXAMPLE":break
    rows.append(r)
print("totals free/excluded/limited/unstarted/nodes/solutions",
      [sum(r[i] for r in rows) for i in range(1,7)],flush=True)

p=[q for q in reversed(P) if 8205//2<q<=8205]
print("large gap profile: (prime, gap arriving, next three gaps)")
print([(p[i],p[i-1]-p[i],tuple(p[j]-p[j+1] for j in range(i,i+3)))
       for i in range(1,len(p)-3) if p[i-1]-p[i]>=24])
```
