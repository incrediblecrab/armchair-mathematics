```python
from math import comb
from collections import Counter

# D = a*alpha - u*sum(x_RR) - v*sum(x_RB), all other heights zero.
# The whole-red and whole-blue line flags force a >= (R-1)u+Bv, Rv.
# These suffice: for the empty flag put max(u/4,v/2) on every red
# element; at a point put max(u,v) on its mate; above a line allocate
# each incident four-flat's demand to its disjoint residual block.
# Unused budget can be added anywhere in the interval.
def evaluate(R,B,u,v):
    m,n=comb(R,2),R*B
    a=max((R-1)*u+B*v,R*v)
    V=a**3-m*u**3-n*v**3
    if V<=0:
        a+=1
        V=a**3-m*u**3-n*v**3
    assert V>0
    P=comb(a-1,3)-m*comb(u,3)-n*comb(v,3)
    return a,V,P

print("R=B=3; (u,v) -> (least big-nef a,V,-chi)")
for u,v in [(0,1),(1,0),(1,1),(2,1),(1,2),(0,3),(3,0),(3,1),(1,3)]:
    print((u,v),evaluate(3,3,u,v))

counts=Counter()
mins={}
for R in range(2,33):
    for B in range(2,33):
        if (R,B)==(2,2): continue
        for u in range(25):
            for v in range(25):
                if u==v==0: continue
                a,V,P=evaluate(R,B,u,v)
                counts["tested"]+=1
                counts["negative" if P<0 else "zero" if P==0 else "positive"]+=1
                for kind,keep in [("all",True),("a>=4",a>=4),
                                  ("both positive and unequal",u*v>0 and u!=v),
                                  ("nonzero point penalty",max(u,v)>=3)]:
                    if keep:
                        key=(P,R,B,u,v,a,V)
                        if kind not in mins or key<mins[kind]: mins[kind]=key
print(dict(counts))
print("minima as (P,R,B,u,v,a,V):",mins)
```
