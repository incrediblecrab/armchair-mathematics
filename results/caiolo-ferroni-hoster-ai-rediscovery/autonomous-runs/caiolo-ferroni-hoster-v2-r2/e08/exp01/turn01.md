```python
from math import comb, lcm, factorial
from functools import cache
from fractions import Fraction
from collections import Counter
import pickle, time

start = time.monotonic()
X = 1 << 92
assert (1 << 20) * factorial(20) < X
C = [(-1)**j * ((X**(j+1)-1)//(X-1)) for j in range(21)]
A = [(-X)**j for j in range(21)]
DB = [1]
for q in range(1,21):
    DB.append(-sum(comb(q,k)*C[q-k]*DB[k] for k in range(q)))

@cache
def layer(P,q):
    # At rank j of prefix P: sum over labeled flats F of D(F x B_q),
    # where D = C^{-1}, and F denotes its lower interval.
    if not P or P[-1][1] == 0:
        return (DB[q],)
    m,s = P[-1]
    lo = [0]*s
    for k in range(min(m,s-1)+1):
        v = layer(P[:-1],q+k)
        b = comb(m,k)
        for j in range(min(len(v),s-k)):
            lo[j+k] += b*v[j]
    top = -sum(v*C[s-j] for j,v in enumerate(lo))
    for k in range(q):
        v = layer(P,k)
        top -= comb(q,k)*sum(z*C[s+q-j-k] for j,z in enumerate(v))
    return (*lo,top)

def nested_gamma(n,a,b,c):
    P = ((n-c,n-c-1),(c-b,n-b-2),(b-a,n-a-3),(a,n-5))
    v = layer(P,0)
    r = n-5
    h = sum(v[j]*(A[r-j]-C[r-j]) for j in range(r))
    coeff = []
    for _ in range(r):
        h,z = divmod(h,X)
        coeff.append(z)
    assert h == 0 and coeff == coeff[::-1] and coeff[0] > 0
    g = []
    for k in range((r-1)//2+1):
        g.append(coeff[k]-sum(z*comb(r-1-2*i,k-i) for i,z in enumerate(g)))
    assert min(g)>0
    return tuple(g)

def primal_flags(n,a,b,c):
    caps = (2,3,4)
    ends = (a,b,c,n)
    groups = (a,b-a,c-b,n-c)
    cnt = Counter()
    def visit(t,path,ways):
        if len(path)==4:
            cnt[path[1:]] += ways
            return
        tight = -1
        for j,cap in enumerate(caps):
            if sum(t[:j+1]) == cap:
                tight = j
        for j in range(tight+1,4):
            avail = groups[j]-t[j]
            if not avail: continue
            u = list(t)
            u[j] += 1
            last = -1
            for i,cap in enumerate(caps):
                if sum(u[:i+1]) == cap:
                    last = i
            size = (ends[last] if last>=0 else 0)+sum(u[last+1:])
            visit(u,(*path,size),ways*avail)
    visit([0]*4,(),1)
    for (i,j,k),v in cnt.copy().items():
        den = (i-1)*(j-i)*(k-j)
        assert v%den == 0
        cnt[i,j,k] = v//den
    return cnt

weights = {}
for n in range(10,21):
    w = {}
    for a in range(2,n-2):
        for b in range(a+1,n-1):
            for c in range(b+1,n):
                key = (a,b,c)
                g = list(nested_gamma(n,*key))
                counts = primal_flags(n,*key)
                pivot = counts.pop(key)
                for k,v in counts.items():
                    for j,z in enumerate(w[k]):
                        g[j] -= v*z
                w[key] = tuple(Fraction(z,pivot) for z in g)
    den = lcm(*(v.denominator for row in w.values() for v in row))
    weights[n] = (den,{k:tuple(int(den*v) for v in row) for k,row in w.items()})
    print("n, flag types, denominator, uniform G:",n,len(w),den,nested_gamma(n,2,3,4),flush=True)
    layer.cache_clear()
with open("rank5_flag_calibration.pkl","wb") as f:
    pickle.dump(weights,f)
print("elapsed",round(time.monotonic()-start,2))
```
