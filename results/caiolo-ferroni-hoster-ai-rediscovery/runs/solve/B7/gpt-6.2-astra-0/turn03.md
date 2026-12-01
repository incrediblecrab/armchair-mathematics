```python
import sys, os, random, time, math
sys.path.insert(0,"/tmp/dual_chow_6o_j81ay")
from chow import *
rng=random.Random(30131)
def gap(g):
    if len(g)<3: return 100
    s=(g[0]/g[-1])**(1/(len(g)-1))
    v=[(a/g[0])*s**i for i,a in enumerate(g)]
    z=sorted(abs(x) for x in np.roots(v[::-1]))
    return min(b/a for a,b in zip(z,z[1:]))
best={}; start=time.time()
def test(a,desc):
    g=gamma(FH(a)[1]); r=ranks[a]
    if r<5: return
    q=gap(g)
    if q<best.get(r,(1e99,))[0]:
        best[r]=q,desc
        if nonreal(g): print("FOUND",r,desc,g,flush=True); raise SystemExit
def single(r):
    t=rng.randrange(6); e=rng.choice([1,2,3,7,31,256,2**16])
    if t<2: a,desc=PG(r,e),f"P({r},{e})"
    elif t==2 and e!=1: a,desc=AG(r,e),f"A({r},{e})"
    elif t==3 and r<=8: a,desc=dowling(r,e),f"D({r},{e})"
    elif t==4 and r<=8: a,desc=partition(r),f"K({r+1})"
    else:
        n=rng.choice([r,r+1,2*r,10*r,100*r,10**5])
        a=node({PG(j,1):comb(n,j) for j in range(r)});desc=f"U({r},{n})"
    return a,desc
for z in range(12000):
    r=rng.randint(5,13)
    a,desc=single(rng.randint(2,r))
    for j in range(rng.randint(1,4)):
        k=rng.randint(1,max(1,r+2-ranks[a])); b,bd=single(k)
        a=prod2(a,b); desc=f"({desc}*{bd})"
        k=rng.randint(max(2,ranks[a]-3),ranks[a]); a=trunc(a,k); desc=f"t{k}{desc}"
    test(a,desc)
    if len(ranks)>200000 or time.time()-start>140: break
print(z,len(ranks),round(time.time()-start,1),sorted(best.items()))
```

