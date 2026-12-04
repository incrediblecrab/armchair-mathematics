```python
from math import comb
from itertools import product
from functools import lru_cache

def ch(n,k):
    return comb(n,k) if 0 <= k <= n else 0
@lru_cache(None)
def K(n,k,d):
    return sum((-1)**j*ch(d,j)*ch(n-d,k-j) for j in range(k+1))
def row(n,k,d,A,B,C):
    return sum(w*K(n,k,m-d) for m,w in zip((1,3,5),(A,B,C)))
def band(n,k,s):
    v=16*ch(n,k)
    return abs(s)<=v and (s-v)%32==0
def partitions(total,n,minimum):
    if n==0:
        if total==0: yield ()
        return
    for z in range(minimum,total//n+1):
        for p in partitions(total-z,n-1,z): yield (z,)+p

for n in range(9,14):
    counts=[0]*5
    survivors=[]
    for A in range(36,16*n+1,2):
        if n*(A-34)>A: continue
        for ep,E in product((-1,1),range(n+1)):
            B=40*ep-8*ep*E-2*A
            C=16*ep-A-B
            if not all(band(n,k,row(n,k,0,A,B,C)) for k in range(n//2+1)): continue
            counts[0]+=1
            for av in partitions(A,n,A-34):
                up=(n-1)*(34-A)//2
                def bs(a):
                    lo=sum(A-34-2*min(a,x) for x in av)-(A-34-2*a)
                    return [b for b in range(-((-lo)//2),up+1) if (b+2*a)%4==0]
                bv=[bs(a) for a in av]
                if not all(bv): continue
                counts[1]+=1
                if not sum(min(l) for l in bv)<=3*B<=sum(max(l) for l in bv): continue
                counts[2]+=1
                # One-bit Laplacian, followed if needed by other one-vertex shell tests.
                for shells in (False,True):
                    acc={(0,0)}
                    for a,bl in zip(av,bv):
                        opts=set()
                        for e,r in product(range(2),range(n)):
                            b=4*r-2*a+(40-4*n)*ep*e+2*(n-1)*(ep-1)-4*ep*E
                            if b not in bl: continue
                            c=16*ep*e-a-b
                            if shells and not all(
                                band(n-1,k,row(n-1,k,0,A-a,B-b,C-c)+sg*row(n-1,k,1,a,b,c))
                                for k in range((n-1)//2+1) for sg in (-1,1)
                            ): continue
                            opts.add((e,b))
                        acc={(u+e,v+b) for u,v in acc for e,b in opts if u+e<=E}
                    if (E,3*B) not in acc: break
                    counts[3+int(shells)]+=1
                    if shells: survivors.append((A,ep,E,av))
    print(n,counts,survivors[:3])
```
