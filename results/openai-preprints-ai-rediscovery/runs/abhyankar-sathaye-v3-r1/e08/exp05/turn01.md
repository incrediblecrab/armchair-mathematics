```python
from sympy.polys.rings import ring
from sympy import QQ
from sympy.polys.polyerrors import ExactQuotientFailed
from collections import Counter

R,x,y,z = ring("x,y,z", QQ)
# Four elementary shears, in order:
# W=x+u(y,z), T=z+v(W,y), Y=y+w(W,T), E=T+e(W,Y).
# Reverse them by subtracting e,w,v,u, in that order.
def choices(a,b):
    return [a,b,a*b,a*a,b*b,a*a+b,a+b*b,
            a*b+b,a*b+a,a*a+a*b,b*b+a*b]
us = [z,y*z,z*z,z*z+y*z,(y+1)*z*z,y*z*z+y*z,z+y*y,z*z+y]
N=Counter()
pool={"quartic":{}, "linear":{}}
def store(kind,G,p,q,word):
    key=tuple(sorted(G.items()))
    if key not in pool[kind]:
        pool[kind][key]=(G,p,q,word)

for i,u in enumerate(us):
    W=x+u
    for j,v in enumerate(choices(W,y)):
        T=z+v
        for k,w in enumerate(choices(W,T)):
            Y=y+w
            for l,e in enumerate(choices(W,Y)):
                H=-v-e              # exactly z-E
                deg=H.degree(z)
                if deg not in (2,4): continue
                N["tested",deg]+=1
                coeff=[R.zero for _ in range(deg+1)]
                for (a,b,c),t in H.items():
                    coeff[c][a,b,0]=t
                word=(i,j,k,l)
                if deg==4:
                    L,D,C,B,A=coeff
                    try: beta=B.exquo(2*A)
                    except ExactQuotientFailed: continue
                    K=C-A*beta**2
                    if D!=beta*K: continue
                    p=A*z*z+K*z+L
                    q=z*z+beta*z
                    assert A*q*q+K*q+L==H
                    G=z-p*p-beta*p
                    N["certified",deg]+=1
                    store("quartic",G,p,q,word)
                else:
                    L,D,A=coeff
                    if A.degree(x)<=0 and A.degree(y)<=0: continue
                    try: b,h=D.exquo(A),L.exquo(A)
                    except ExactQuotientFailed: continue
                    p=A*z
                    q=z*z+b*z+h
                    assert A*q==H
                    G=z-p*p-b*p-h
                    N["certified",deg]+=1
                    store("linear",G,p,q,word)

print("counts:",dict(N))
for kind,bucket in pool.items():
    # Keep only genuinely three-variable candidates without an immediately
    # triangular base variable. Do not equate this filter with noncoordinateness.
    def worth(G):
        return all(G.degree(t)>0 for t in (x,y,z)) and all(
            len(tuple(G.diff(t).items()))>1 or
            G.diff(t).degree(x)>0 or G.diff(t).degree(y)>0 or G.diff(t).degree(z)>0
            for t in (x,y,z))
    rows=[row for row in bucket.values() if worth(row[0])]
    print(kind,"distinct",len(bucket),"after filter",len(rows))
    # Print reconstruction indices instead of possibly very long polynomials.
    rows.sort(key=lambda row:(len(row[0]),sum(max(m) for m in row[0]),row[-1]))
    for G,p,q,word in rows[:16]:
        print(word,"terms",len(G),"p =",str(p)[:150],"q =",str(q)[:100])
```
