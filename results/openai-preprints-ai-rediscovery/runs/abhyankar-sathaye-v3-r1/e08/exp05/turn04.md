```python
from sympy.polys.rings import ring
from sympy.polys.polyerrors import ExactQuotientFailed
from sympy import QQ
from itertools import product
from collections import Counter

R,x,y,z = ring("x,y,z", QQ)
ts=(x,y,z)
def choices(a,b):
    return [a,b,a*b,a*a,b*b,a*a+b,a+b*b,a*b+b,a*b+a,a*a+a*b,b*b+a*b]
us=[z,y*z,z*z,z*z+y*z,(y+1)*z*z,y*z*z+y*z,z+y*y,z*z+y]
def key(f): return tuple(sorted(f.items()))
def scalar(f): return all(m==(0,0,0) for m in f)
cache={}
def divisors(f,power):
    k=(key(f),power)
    if k not in cache:
        _,fac=f.factor_list()
        ds=[R.one]
        for g,e in fac:
            ds=[d*g**j for d,j in product(ds,range(e//power+1))]
        cache[k]=[d for d in ds if not scalar(d)]
    return cache[k]

def elementary(G):
    ds=[G.diff(t) for t in ts]
    if any(d and scalar(d) for d in ds): return "constant partial"
    for i,j in product(range(3),repeat=2):
        if i==j or not ds[j]: continue
        for c in (1,-1):
            try: S=(ds[i]-c).exquo(ds[j])
            except ExactQuotientFailed: continue
            if S.degree(ts[j])<=0: return "integrable shear"
    return None

counts=Counter()
pool={}
for i,u in enumerate(us):
    W=x+u
    for j,v in enumerate(choices(W,y)):
        T=z+v
        for k,w in enumerate(choices(W,T)):
            Y=y+w
            for l,e in enumerate(choices(W,Y)):
                H=-v-e
                n=H.degree(z)
                if n not in (2,4): continue
                L,D,C=[H.coeff_wrt(z,r) for r in range(3)]
                candidates=[]
                if n==4:
                    B,A=[H.coeff_wrt(z,r) for r in (3,4)]
                    # Nonmonic inner quadratic q=d*z²+b*z. Its constant
                    # term can be absorbed by translating p's argument.
                    for d in divisors(A,2):
                        a=A.exquo(d*d)
                        try:
                            b=B.exquo(2*a*d)
                            k1=(C-a*b*b).exquo(d)
                        except ExactQuotientFailed: continue
                        if D!=k1*b: continue
                        candidates.append((a*z*z+k1*z+L,d*z*z+b*z,d))
                else:
                    # An affine outer p=d*z+L permits d not dividing L:
                    # translating the original z by L reduces this to
                    # a linear-divisor exchange for the translated E.
                    for d in divisors(C.gcd(D),1):
                        candidates.append((d*z+L,C.exquo(d)*z*z+D.exquo(d)*z,d))
                for p,q,d in candidates:
                    assert p.compose(z,q)==H
                    G=z-q.compose(z,p)
                    counts[n,"word/divisor"]+=1
                    kk=(n,key(G))
                    if kk in pool: continue
                    status=elementary(G)
                    if status is None and n==2 and d.compose([(x,W),(y,Y)])==d:
                        status="fixed divisor after translation"
                    pool[kk]=(G,p,q,d,(i,j,k,l),status)
                    counts[n,status or "remaining"]+=1
print("rational nonconstant divisor counts:",dict(counts))
for n in (4,2):
    rows=[row for (nn,_),row in pool.items() if nn==n and row[-1] is None]
    rows.sort(key=lambda t:(len(t[0]),sum(map(len,t[1:4])),t[4]))
    print("remaining degree",n,len(rows))
    for G,p,q,d,word,_ in rows[:20]:
        print(word,"d",d,"terms",len(G),"p",str(p)[:150],"q",str(q)[:150])
```
