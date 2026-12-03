```python
from math import isqrt
from fractions import Fraction as F
from collections import Counter

# Resolve the global leaderboard, including the best site with i != m.
H = 10000

def above(s, a, b):
    aa, bb, ab2 = a*a, b*b, (a*b)**2
    prev, cur, last, changes = 0, 1, 1, 0
    for v in s:
        prev, cur = cur, (aa-v*bb)*cur-ab2*prev
        if cur:
            sign = 1 if cur>0 else -1
            changes += sign != last
            last = sign
    return changes

def spine(k,m,d,i):
    s = [0]*(d+2*m+2)
    s[m] = s[m+d] = k
    s[m+i] = 1
    return s

def race(s,M):
    U = max(s)+3
    c1 = c2 = 0
    b = 1
    for _ in range(160):
        b *= 2
        a1, a2 = (2*c1+1)*U, (2*c2+1)*U
        j = above(s,a1,b)
        k = j if a1==a2 else above(s,a2,b)
        c1, c2 = 2*c1+(j>=1), 2*c2+(k>=2)
        lo, hi = (c1-c2-1)*U, (c1-c2+1)*U
        if lo>0 and M*lo*lo > (H*b)**2:
            return True
        if M*hi*hi < (H*b)**2:
            return False
    raise ArithmeticError("unresolved threshold")

def fullgap(s,b):
    roots = []
    for rank in (1,2):
        l,r = 0,(max(s)+3)*b
        while r-l>1:
            a = (l+r)//2
            if above(s,a,b)>=rank:
                l=a
            else:
                r=a
        roots.append(l)
    delta=roots[0]-roots[1]
    return F(delta-1,b),F(delta+1,b)

def possible(n,M):
    for k in range((n-6)//2+1):
        if k>=3:
            t=isqrt(10**8*(k+2))-20610
            K=1+(10**8*(k+2)+t*t-1)//(t*t)
            u=k+2+(k==3)
            powers=[1]
            for _ in range(n):
                powers.append(powers[-1]*u)
        for m in range((n-6)//2-k+1):
            d=n-2*k-2*m-3
            if k<=2:
                a,b=[(5,3),(18,5),(43,10)][k]
                D=d+2*m+1+(m==0)
                if 16*(a-b)**4*b**(D-1)*M > (H*n*D)**2*a**(D+3):
                    continue
            elif M>(H*K)**2*powers[d-1]:
                continue
            imax=(d-1)//2
            seq=([m] if 1<=m<=imax else [])+[i for i in range(1,imax+1) if i!=m]
            for i in seq:
                if k>=3:
                    C,e=(8,2*i+1) if i<m else ((4,2*i+3) if i==m
                              else ((5 if k>=4 else 64),2*m+1))
                    if M>(C*H*K)**2*powers[e]:
                        continue
                yield k,m,d,i

direct=0
near=[]
ambiguous=0
for n in range(35,200):
    M=max((h-1)**(n-2*h-2) for h in range(3,(n-2)//2+1))
    assert M>(1000*H)**2
    preliminary=[]
    for k,m,d,i in possible(n,M):
        direct+=1
        if not race(spine(k,m,d,i),M):
            preliminary.append((k,m,d,i))
    if preliminary:
        b=1<<max(96,3*n)
        cs=[fullgap([h]+[0]*(n-2*h-2)+[h],b) for h in range((n-2)//2+1)]
        win=min(range(len(cs)),key=lambda h:cs[h][1])
        G=cs[win]
        assert all(G[1]<v[0] for h,v in enumerate(cs) if h!=win)
        for k,m,d,i in preliminary:
            g=fullgap(spine(k,m,d,i),b)
            lo,hi=g[0]/G[1],g[1]/G[0]
            if hi < H:
                near.append((lo,hi,(n,k,m,d,i),win))
            elif lo<=H:
                ambiguous+=1
assert not ambiguous
near.sort()
print("Screen survivors requiring rational inertia:",direct,
      "strictly below ratio 10000:",len(near),"by order:",
      sorted(Counter(v[2][0] for v in near).items()))
def show(row):
    lo,hi,obj,h=row
    print("(n,k,m,d,i), winning comet h, enclosure of 10^6 * ratio:",
          obj,h,(10**6*lo//1,-(-10**6*hi//1)))
print("Global order among low-ratio parameter tuples:")
for j,row in enumerate(near[:10]):
    assert all(row[1]<v[0] for v in near[j+1:])
    show(row)
off=[v for v in near if v[2][2]!=v[2][4]]
assert off and all(off[0][1]<v[0] for v in off[1:])
print("Best i != m out of the full family:")
show(off[0])
```
