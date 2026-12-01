```python
from cfh_matroid_search import *
import random, time
rng=random.Random(72531)
start=time.monotonic()
def primitive(r):
    t=rng.choice(["U","U","B","P","A"])
    k=rng.choice([2,3,5,11,101,1009])
    if t=="B":return boolean(r),("B",r)
    if t=="U":
        n=rng.choice([r+1,2*r,5*r,r+k,r+k*k,10**5])
        return uniform(r,n),("U",r,n)
    return (pg if t=="P" else ag)(r,k),(t,r,k)

best={}; cnt=0
while time.monotonic()-start<100 and cnt<30000:
    r=rng.randint(5,15)
    a=rng.randint(2,r); b=rng.randint(max(1,r-a),r)
    M,desc=primitive(a); N,desc2=primitive(b)
    M=dsum(M,N,r)
    desc=(desc,desc2,r)
    if rng.random()<.25:
        b=rng.randint(1,4)
        N,d=primitive(b)
        s=rng.randint(r,min(r+b,17))
        M=dsum(M,N,s)
        desc=(desc,d,s)
    g=gamma(chow(M))
    roots=np.roots([c/g[0] for c in g[::-1]])
    if max(abs(x.imag) for x in roots)>1e-6*max(1,max(abs(x.real) for x in roots)):
        import sympy as sp
        x=sp.Symbol("x")
        p=sp.Poly.from_list(g[::-1],x)
        if sum(m for _,m in p.intervals())<p.degree():
            print("FOUND",desc,g,roots,flush=True)
            break
    a=sorted(np.abs(roots))
    sep=min((v-u)/v for u,v in zip(a,a[1:]))
    r=len(chow(M))
    if r not in best or sep<best[r][0]:best[r]=(sep,desc)
    cnt+=1
print(cnt,best)
```

