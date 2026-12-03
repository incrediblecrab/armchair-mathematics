```python
from math import isqrt
from collections import Counter
import sympy as sp

Q = 1 << 96

def spine(k,m,d,i):
    v = [0]*(d+2*m+2)
    v[m] = v[m+d] = k
    v[m+i] = 1
    return v

def comet(n,h):
    return [h]+[0]*(n-2*h-2)+[h]

def above(v,a):
    aa,bb,ab2=a*a,Q*Q,(a*Q)**2
    prev,cur,last,changes=0,1,1,0
    for s in v:
        prev,cur=cur,(aa-s*bb)*cur-ab2*prev
        if cur:
            sg=1 if cur>0 else -1
            changes += sg != last
            last=sg
    return changes

def isolate(v):
    roots=[]
    for rank in [1,2]:
        lo,hi=0,(max(v)+3)*Q
        while hi-lo>1:
            a=(lo+hi)//2
            if above(v,a)>=rank:
                lo=a
            else:
                hi=a
        roots.append((lo,hi))
    (l1,u1),(l2,u2)=roots
    return roots,(l1-u2,u1-l2)

C=[isolate(comet(35,h)) for h in range(17)]
cs=sorted(range(len(C)),key=lambda h:C[h][1][0])
assert all(C[a][1][1]<C[b][1][0] for a,b in zip(cs,cs[1:]) if {a,b}!={0,1})
G=C[cs[0]][1]
print("n=35 comet winner and runner-up (h, rank cells, gap cell), scaled by 2^96:")
for h in cs[:2]:
    print(h,C[h])
print("n=35 closest group (k,m,d)=(6,4,12): site, rank cells, gap cell, floor/ceil of 10^6*g/G")
data=[]
for i in [4,1,2,3,5]:
    roots,(L,U)=isolate(spine(6,4,12,i))
    data.append((L,U,i,roots))
for L,U,i,roots in sorted(data):
    print(i,roots,(L,U),(10**6*L//G[1],-(-10**6*U//G[0])))

# Independently verify the only non-monotone scalar inequality in the
# diagonal-imbalance screen by a rational Sturm count on [0,2/5].
y=sp.symbols('y')
num=sp.cancel(((1-y)/(1+y**3) - 1/((1+y)*(1+y+y**2))-y/4)/y)
f=sp.Poly(sp.fraction(num)[0],y)
print("V-A-y/4 bound after factoring y:",num,
      "numerator at 0:",f.eval(0),"# roots [0,2/5]:",f.count_roots(0,sp.Rational(2,5)))
assert f.eval(0)>0 and f.count_roots(0,sp.Rational(2,5))==0

# Count groups and sites that would actually require the imbalance
# argument (or a direct computation), rather than the coupling bound.
remaining=Counter()
last={}
for n in range(35,200):
    M=max((h-1)**(n-2*h-2) for h in range(3,(n-2)//2+1))
    for k in range(3,(n-6)//2+1):
        t=isqrt(10**8*(k+2))-20610
        K=1+(10**8*(k+2)+t*t-1)//(t*t)
        u=k+2+(k==3)
        for m in range((n-6)//2-k+1):
            d=n-2*k-2*m-3
            if M <= (1873*K)**2*u**(d-1):
                remaining[n]+=(d-1)//2
                last[n]=max(last.get(n,0),m)
print("k>=3 not cleared by coupling alone:",sum(remaining.values()),
      "largest m among them:",max(last.values()),
      "at n=199:",remaining[199],last.get(199))
```
