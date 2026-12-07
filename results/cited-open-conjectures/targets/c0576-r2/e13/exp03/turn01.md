```python
from itertools import product
from math import comb

def C(n,k):
    return comb(n,k) if n>=k else 0

# Compress a block-height choice by its marked pairs. Baseline height s is
# the sum of their heights, forced by the flag {H} and disjointness.
# Baseline blocks contribute zero to both losses (at most two marked pairs).
def losses(m,t):
    s=sum(m)
    p=sum(x*y for i,x in enumerate(m) for y in m[i+1:])
    return t**3+3*s*t*t+6*p*t, C(t,3)+s*C(t,2)+p*t

def profiles(a,y,z):
    h=a-3
    c=(2,y,z)                 # 12,34,78
    vt,qt=losses(c[:2], h-2-y)
    v=a**3-sum(3*a*x*x-2*x**3 for x in c)-vt
    q=C(a-1,3)+sum((1-a)*C(x,2)+2*C(x+1,3) for x in c)-qt
    # [12,E] and [34,E] each leave 3 after T. [78,E] is unspent.
    caps=(3,3,a-z)
    types=[]
    for I in [(0,), (1,), (2,), (0,2), (1,2)]:
        if not all(c[i] for i in I): continue
        m=tuple(c[i] for i in I)
        s=sum(m)
        # Pairwise packing with T: b <= 3+c(H intersect T).
        # If the intersection isn't a marked pair, its height is zero.
        hi=min(h,3+sum(c[i] for i in I if i<2))
        for b in range(s+1,hi+1):
            dv,dq=losses(m,b-s)
            if dq:
                use=tuple(b-c[i] if i in I else 0 for i in range(3))
                types.append((I,b,dv,dq,use))
    out=[]
    def rec(j,V,Q,cap,path):
        if j==len(types):
            # Every remaining score-positive unmarked block has height 3.
            lo=max(0,Q+1)
            hi=(V-1)//27
            if lo<=hi:
                out.append((tuple(path),lo,hi,V,Q))
            return
        I,b,dv,dq,use=types[j]
        n=0
        while V>0 and min(cap)>=0:
            rec(j+1,V,Q,cap,path+([((I,b),n)] if n else []))
            V-=dv; Q-=dq
            cap=tuple(x-u for x,u in zip(cap,use))
            n+=1
    rec(0,v,q,caps,[])
    return v,q,out

for a,y,z in product((7,8,9),range(3),range(3)):
    v,q,out=profiles(a,y,z)
    print((a,y,z),"base V,Q",(v,q),"relaxed sign-compatible profiles",len(out),
          "unmarked-height-3 range",
          (min(p[1] for p in out),max(p[2] for p in out)) if out else None,
          "first",out[:1])
```
