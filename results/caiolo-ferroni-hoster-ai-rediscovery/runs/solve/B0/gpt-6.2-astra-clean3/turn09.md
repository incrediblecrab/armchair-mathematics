```python
from functools import lru_cache
from math import comb, gcd, log10
from functools import reduce
@lru_cache(None)
def Q(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(None)
def inside(x,c,a,f,p,q):
    return Q(c,f,p)*sum((-1)**i*p**comb(i,2)*Q(c-f,i,p)*Q(x-f-i,a-f-i,q) for i in range(min(c-f,a-f)+1))
def calc(s,b,p,q,cap,extra):
    top=(s,s,extra,b)
    sp=[(x,c) for x in range(s+1) for c in range(x+1) if inside(s,s,x,c,p,q)>0]
    T=sorted([(x,c,e,t) for x,c in sp for e in range(extra+1) for t in range(b+1) if x+e+t<cap],key=lambda v:v[0]+v[2]+v[3])+[top]
    F=[]
    for i,(x,c,e,t) in enumerate(T):
        if not i:F.append([1]);continue
        last=i==len(T)-1;r=cap if last else x+e+t
        g=[0]*((r-last)//2+1)
        for j,(a,f,h,k) in enumerate(T[:i]):
            if a>x or f>c or h>e or k>t:continue
            co=inside(x,c,a,f,p,q)*Q(e,h,q)*q**((x-a)*h)*Q(t,k,p)*p**((c-f)*k)
            if not co:continue
            d=r-(a+h+k);v=co if d%2 else -co
            for z in range((d-last)//2+1):
                m=v*(-1)**z*comb(d-last-z,z)
                for l,w in enumerate(F[j]):g[l+z]+=w*m
        F.append(g)
    return F[-1]
def primitive(a):
    while a and not a[-1]:a.pop()
    if a:
        v=reduce(gcd,a);return [i//v for i in a]
    return a
def sturm(g):
    a=primitive(g[:]);b=primitive([i*g[i] for i in range(1,len(g))]);s=[a,b]
    while b:
        while len(a)>=len(b):
            n=len(a)-len(b);v=a[-1];w=b[-1];t=1 if w>0 else -1
            a=primitive([t*(w*x-(v*b[i-n] if i>=n else 0)) for i,x in enumerate(a)])
        c=[-x for x in a]
        if not c:break
        s.append(c);a,b=b,c
    def var(v):return sum((a>0)!=(b>0) for a,b in zip(v,v[1:]))
    minus=[(-1)**(len(p)-1)*p[-1] for p in s];zero=[p[0] for p in s if p[0]]
    return var(minus),var(zero),len(s[-1])-1
for p,m in [(2,2),(7,4),(503,12)]:
    g=calc(9,7,p,p**m,17,2)
    print("p,m",p,m,"log successive ratios",[round(log10(a)-log10(b),3) for a,b in zip(g,g[1:])], "Sturm V(-inf),V(0),gcd degree:",sturm(g),flush=True)
```
