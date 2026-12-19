```python
from math import comb
from functools import cache
from collections import Counter

@cache
def rows(t,N):
    W, C = 1, 1
    out = [(W,C)]
    for i in range(1,N+1):
        a = t+2*i
        C = C*(a-1)*(a-2)//(i*(a-i-1))
        W = 4*W + (t-1)*C//(a-1)
        out.append((W,C))
    return out

def scan(m,params):
    params=list(params)
    stats=Counter()
    small=[]
    for p,q in params:
        u,v=rows(p,m+1),rows(q,m+1)
        P=[2*u[x][0]*v[m-x][0] for x in range(m+1)]
        M=max(P)
        tie=P.count(M)>1
        for x,Px in enumerate(P):
            k=m+1-x
            a,b=p+2*x,q+2*k-1
            if x*b<=k*a:
                continue
            W,C=u[x]
            D=v[k][1]
            r=D*k//b
            if W*D*(x*b-k*a)<(M+1-Px)*a*b:
                continue
            h=x
            T=C*a//(a-x)
            E=0
            while b*h>a*k:
                E+=D*(T*h//a)-r*T
                T=T*h//(a-h+1)
                h-=1
            if Px+E>M:
                stats["survivors"]+=1
                stats["optimal_split"]+=Px==M
                stats["tied_M"]+=tie
                holeStar=(u[x][0]-C)  # corrected below: number of holes containing a fixed point
                # W = sum_{h<=x} C(a-1,h) + sum_{h<x} C(a-1,h)
                holeStar=(W-C)//2
                HS=Px-W*r+D*holeStar
                stats["hole_star_gains"]+=HS>M
                item=(not tie,(W*D).bit_length(),p,q,x,k, (M-Px).bit_length(),(Px+E-M).bit_length())
                small.append(item)
    print("s",2*m+1,"pairs",len(params),dict(stats),
          "smallest (not tie, size bits, p,q,x,k, deficit bits, excess bits)",sorted(small)[:4],flush=True)

scan(4,((p,q) for p in range(2,181) for q in range(2,181)))
ts=(2,3,4,5,7,9,10,12,16,24,32,48,64,100,150)
for m in (20,32,48,64,96,128,192,256,384,512,768,1024):
    scan(m,((p,q) for p in ts for q in ts if p<=q))
    rows.cache_clear()
```
