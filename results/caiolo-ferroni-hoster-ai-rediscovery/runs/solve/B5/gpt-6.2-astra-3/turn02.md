```python
from pathlib import Path
w=Path("/tmp/dual_chow__4pk23fg")
exec((w/"dc.py").read_text())
(w/"search.py").write_text(r'''
import numpy as np
from math import log,exp
def score(g):
    # Balance the constant and leading coefficients before numerical screening.
    if len(g)<3: return 0.
    m=len(g)-1; a=log(g[0]); slope=(log(g[-1])-a)/m
    v=[log(t)-a-i*slope for i,t in enumerate(g)]
    roots=np.roots([exp(t-max(v)) for t in reversed(v)])
    if any(abs(z.imag)>1.e-5*max(1.e-12,abs(z)) for z in roots):
        return -1.
    z=sorted(log(max(1.e-300,abs(t))) for t in roots)
    return min(b-a for a,b in zip(z,z[1:]))
def check(P,tag):
    h=chow(P); g=gamma(h); s=score(g)
    if s<0 and not real(g):
        print("EXACT COUNTEREXAMPLE:",tag,h,g,flush=True)
        raise SystemExit
    return s
''')
exec((w/"search.py").read_text())
import random,time
rnd=random.Random(310); best=(1.e9,None); start=time.time(); ncheck=0
for _ in range(2600):
    r=rnd.randrange(5,15)
    a=rnd.randrange(2,r+1); b=rnd.randrange(max(1,r-a),r+1)
    def draw(j):
        if rnd.randrange(2):
            q=rnd.choice([2,3,7,31,257,1009,65537])
            return geom(j,q),('PG',j,q)
        n=rnd.choice([j,j+1,j+2,2*j,5*j,64*j,4000*j])
        return uniform(j,n),('U',j,n)
    P,A=draw(a); Q,B=draw(b)
    tag=(A,B,r)
    s=check(prod(P,Q,r),tag); ncheck+=1
    if 0<=s<best[0]: best=(s,tag)
    if time.time()-start>85: break
print("Truncated two-factor searches:",ncheck,"closest root log-gap:",best)
```

