```python
from functools import cache
from itertools import product
from math import comb

# Seek a short all-q certificate: common rational separators for the
# three gamma quartics, certified by integer forward differences in q.
trace = [(0,0,0), (1,0,1), (0,1,1), (1,1,1), (2,2,2)]

@cache
def gb(q,n,k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(q,n-1,k-1) + q**k * gb(q,n-1,k)

@cache
def ext(q,m,p,u,l):
    return q**((2-l)*(u-p)) * gb(q,m-p,u-p)

def gamma(q,c):
    mult = [1,q+1-c,q+1-c,c,1]
    states = sorted((p+t+trace[w][2], p,t,w)
                    for p,t,w in product(range(4),range(5),range(5))
                    if mult[w])
    done = []
    for r,p,t,w in reversed(states):
        d = 9-r
        v = [0]*d + [(-1)**d]
        for s,u,j,y,f in done:
            if u<p or j<t or not (w==0 or y==4 or w==y):
                continue
            h = s-r
            assert h>0
            l,b,_ = trace[y]
            n = ext(q,3,p,u,l)*ext(q,4,t,j,b)*(mult[y] if w==0 else 1)
            for i,a in enumerate(f):
                z = -(-1)**h*n*a
                for k in range(i,i+h+1):
                    v[k] += z
        if d:
            assert v.pop()==0 and v==v[::-1]
        done.append((r,p,t,w,v))
    g = []
    for i in range(5):
        g.append(v[i]-sum(a*comb(8-2*j,i-j) for j,a in enumerate(g)))
    return g

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

names = ("identity","translation","scaling")
samples = {name:[gamma(q, (q+1,1,2)[i]) for q in range(2,28)]
           for i,name in enumerate(names)}

def cert(rows,a,b,sign):
    # b=0 returns the quartic's leading coefficient (a=1).
    vals = [sign*sum(g[k]*(-a)**k*b**(4-k) for k in range(5)) for g in rows]
    ds = differences(vals)
    assert ds.pop() == 0  # order 25; the proved degree bound is 24
    return (ds[0], min(ds), sum(x<0 for x in ds), sum(x==0 for x in ds))

for a,b,sgn in [(0,1,1),(1,8,-1),(5,7,1),(7,10,1),(4,1,-1),(1,0,1)]:
    print("separator (a,b), required sign", (a,b),sgn)
    for name in names:
        print(name, "(signed value at 2, min signed difference, # negative, # zero):",
              cert(samples[name],a,b,sgn))
```
