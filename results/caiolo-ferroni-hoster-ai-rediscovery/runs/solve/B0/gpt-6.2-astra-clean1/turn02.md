```python
import sys,pathlib
p=pathlib.Path('/tmp/dualchow_k575jlys')
sys.path.insert(0,str(p))
from dc import *
(p/'search.py').write_text(r'''
from dc import *
import math
def hf(m):
    rk,z=m; fs=[[1]]
    for j in range(1,len(rk)):
        f=[0]*(rk[j]+2); h=[0]*(rk[j]+1)
        for i in np.flatnonzero(z[j,:j]):
            k=rk[j]-rk[i]; a=(-1)**(1+k)*int(z[j,i])
            for l,y in enumerate(fs[i]):
                v=a*y; f[l]+=v;f[l+k+1]-=v;h[l+k]-=v
        for l in range(1,len(f)):f[l]+=f[l-1]
        f.pop();fs.append(f)
    if len(rk)==1:return [1]
    h=[v+w for v,w in zip(h,f)]
    assert h.pop()==0
    return h
def affine(r,q):
    ranks,z=geom(r,q)
    for j in range(1,r+1):
        for i in range(1,j):z[j,i]=q**(j-i)*qC(j-1,i-1,q)
    return ranks,z
def series(m,n):return trunc(prod(m,geom(n)),m[0][-1]+n-1)
def extend(m,n):return trunc(prod(m,geom(m[0][-1]) if n==m[0][-1] else uniform(min(n,m[0][-1]),n)),m[0][-1])
def qtr(m,k):return trunc(m,min(m[0][-1],k))
def score(g):
    lg=[math.log(c) if c else float('-inf') for c in g]; sc=(lg[0]-lg[-1])/(len(g)-1)
    v=[s+i*sc-lg[0] for i,s in enumerate(lg)]
    roots=sorted(np.roots(np.exp(np.array(v[::-1])-max(v))),key=lambda t:t.real)
    if any(abs(t.imag)>1e-8*abs(t.real) for t in roots):return -1
    return min(math.log(abs(t/u)) for t,u in zip(roots,roots[1:]))
''')
from search import *
from random import Random
rng=Random(72)
best={}; trials=0
for t in range(1400):
    a,b=[rng.randrange(2,9) for _ in range(2)]
    def mk(a):
        s=rng.randrange(4); q=rng.choice([2,4,13,101,10007]); n=rng.choice([a+1,2*a,127,10001]);r=rng.randint(a,a+2)
        return [(uniform(a,n),f'U{a},{n}'),(trunc(geom(r,q),a),f'T{a}PG{r},{q}'),(trunc(affine(r,q),a),f'T{a}AG{r},{q}'),(geom(a),f'B{a}')][s]
    m,ma=mk(a);l,la=mk(b); r=rng.randint(5,max(5,a+b));r=min(r,a+b)
    k=rng.randrange(0,4)
    if k:
        for i in range(k):m=cone(m,7)
        ma=f'cone{k}({ma})'
    m=trunc(prod(m,l),r);g=gamma(hf(m))
    if len(g)<3:continue
    s=score(g);trials+=1
    if r not in best or s<best[r][0]:best[r]=(round(s,6),ma,la)
    if s<0 and not real(g):print('HIT',r,ma,la,g);break
print(trials,best)
```
