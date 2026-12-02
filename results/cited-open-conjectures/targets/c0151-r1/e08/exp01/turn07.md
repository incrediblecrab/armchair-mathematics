```python
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, ceil

# Exact size-only separation of the 11-vertex optimum. Its complement H
# consists of cycles of lengths 3,3,5. Four vertices span at most 3 H edges.
def lower(s):
    if len(s)==1: return Q(88)
    l,r=Q(0),Q(11)
    for _ in range(20):
        m=(l+r)/2
        if sum(Q(p)/(p+m) for p in s)>1: l=m
        else: r=m
    I=max(5-len(s),sum(max(0,comb(p,2)-p+(p==4)) for p in s))
    return (121-sum(p*p for p in s)-88-r*r+4*I-6*r+
            2*l*l/(1-sum((Q(p)/(p+r))**2 for p in s)))
S=[s for k in range(1,5) for s in combinations_with_replacement(range(1,12),k)
   if sum(s)==11 and s!=(2,3,3,3)]
v,s=min((lower(s),s) for s in S)
print("other size types, weakest type, floor(100*lower):",len(S),s,int(100*v))
assert v>70
# Simpler certified stability coefficients.
assert Q(111851776,155476803)>Q(23,32) and Q(864,1103)<Q(47,60)
print("universal saving/F with rounded b:",4*Q(23,32)-2-(2+4*Q(47,60))*Q(17,100))

# Supply small integer upper bounds for the three exact Bernstein
# coefficients in the circular-core certificates, using 1/1000 units.
cases=[
((0,3,6,9),11,(1,4,7,11)),((0,3,6,10),11,(0,1,4,9)),
((0,3,7,10),11,(0,1,5,9)),((0,1,4,7,10),22,(0,2,5,9)),
((0,1,4,7,11),22,(0,2,5,9)),((0,2,5,8,11),22,(0,3,6,9)),
((0,1,4,5,8,11),16,(0,2,6,9)),((0,1,4,7,8,11),16,(0,2,5,9))]
for heavy,h,cuts in cases:
    R=Q(1,h)
    parts=[[(a+j)%14 for j in range((b-a)%14)]
           for a,b in zip(cuts,cuts[1:]+cuts[:1])]
    def sizes(x):
        return [sum(1 if i in heavy else x for i in p) for p in parts]
    def props(x):
        z=sizes(x)
        return [Q(v)/sum(z) for v in z]
    u,v=props(0),props(R)
    rlo=Q(3,4)-max(sum((p-Q(1,4))**2 for p in y) for y in (u,v))
    al=[min(i,j)/(Q(3,4)+min(i,j)) for i,j in zip(u,v)]
    ah=[max(i,j)/(rlo+max(i,j)) for i,j in zip(u,v)]
    dlo=1-sum(a*a for a in ah)
    assert dlo>0
    def excess(x):
        w=[1 if i in heavy else x for i in range(14)]
        z=sizes(x)
        U=-Q(3,4)*sum((a-Q(sum(z))/4)**2 for a in z)
        col={v:i for i,p in enumerate(parts) for v in p}
        for i,j in combinations(range(14),2):
            a,b=col[i],col[j]
            edge=3<=j-i<=11
            if a==b and edge: U+=w[i]*w[j]*(2+4*(1-al[a])**2/dlo)
            if a!=b and not edge:
                U+=w[i]*w[j]*(2-4*(1-ah[a])*(1-ah[b])/Q(3,4))
        return U
    A,C=excess(Q(0)),excess(R)
    B=2*excess(R/2)-(A+C)/2
    bounds=tuple(ceil(1000*z) for z in (A,B,C))
    assert max(bounds)<=0
    print(heavy,h,cuts,bounds)
```
