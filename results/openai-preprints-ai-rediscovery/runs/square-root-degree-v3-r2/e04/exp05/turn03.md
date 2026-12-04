```python
import itertools as I, math, numpy as np, sympy as S
from fractions import Fraction as Fr
from functools import lru_cache

# Labels p, 1-p, p², 1-p². Complementing the output is equivalent to
# complementing every input, by self-duality of the quintic.
N = 11
def poly(*a):
    return np.array(a + (0,)*(N-len(a)), dtype=np.int64)
def mul(a,b):
    return np.convolve(a,b)[:N]
one, p, p2 = poly(1), poly(0,1), poly(0,0,1)
xs = [p,one-p,p2,one-p2]
triples = list(I.combinations_with_replacement(range(4),3))
def prod(polys):
    v = one
    for z in polys: v = mul(v,z)
    return v
blocks = []
for labels in triples:
    x = [xs[i] for i in labels]
    u,v = prod(x),prod([one-z for z in x])
    ds = []
    for i in sorted(set(labels)):
        k = labels.index(i)
        other = x[:k]+x[k+1:]
        ds.append((i//2,labels.count(i),prod(other),prod([one-z for z in other])))
    blocks.append((u,v,one-u-v,ds,sum(i<2 for i in labels)))

X = S.Symbol("X")
def trim(a):
    a = list(map(int,a))
    while a and not a[-1]: a.pop()
    return tuple(a)
@lru_cache(None)
def roots(a):
    P = S.Poly.from_list(list(reversed(a)),gens=X,domain=S.ZZ)
    def frac(v): return Fr(int(v.p),int(v.q))
    return [(frac(l),frac(h)) for (l,h),e in
            P.intervals(eps=S.Rational(1,10**9),inf=0,sup=1)
            if (l,h) not in [(0,0),(1,1)]]

def enclosure(a,l,h):
    lo = hi = 0
    for k in reversed(a):
        lo = lo*(l if lo>=0 else h)+k
        hi = hi*(h if hi>=0 else l)+k
    return lo,hi

best = {}
fail = []
num = nroots = nident = nc = 0
for ids in I.product(range(20),repeat=3):
    if ids != min(ids,ids[1:]+ids[:1],ids[2:]+ids[:2]): continue
    B = [blocks[i] for i in ids]
    u,v,w,ds,t = map(list,zip(*B))
    center = one-sum(mul(u[i]+v[i],w[(i+1)%3]) for i in range(3))
    bias0 = sum(mul(u[i],w[(i+1)%3]) for i in range(3))
    for j,c in enumerate(xs):
        num += 1
        eq = trim(bias0+mul(c,center)-p)
        if eq:
            intervals = roots(eq)
            nroots += len(intervals)
            if not intervals: continue
        else:
            nident += 1
            intervals = [(Fr(0),Fr(1))]
        # Every maximal support is a full current triple plus two next
        # bits, or the center plus two current and two next bits.
        # All rows have size five. Since lambda>2, type 1 is heavier.
        r = max(max(t[i],int(j<2)+min(2,t[i]))+min(2,t[(i+1)%3]) for i in range(3))
        s = 5-r
        lam = (r+math.sqrt(r*r+8*s))/2
        T = 10**6
        k = int(math.sqrt(lam)*T)-1
        assert k>0 and k**4 <= r*k*k*T*T+2*s*T**4
        low = Fr(k,T)
        D = [(j//2,1,trim(center))]
        H = [u[i]-mul(c,u[i]+v[i]) for i in range(3)]
        for i in range(3):
            for typ,m,du,dv in ds[i]:
                z = mul(du+mul(c,dv-du),w[(i+1)%3])+mul(H[(i-1)%3],dv-du)
                D.append((typ,m,trim(z)))
        while intervals:
            l,h = intervals.pop()
            mid = (l+h)/2
            U = [Fr(0),Fr(0)]
            V = [0.,0.]
            for typ,m,z in D:
                ab = enclosure(z,l,h)
                U[typ] += m*max(map(abs,ab))
                V[typ] += m*abs(sum(a*float(mid)**i for i,a in enumerate(z)))
            rho = (V[0]+math.sqrt(V[0]**2+8*float(mid)*V[1]))/2
            result = (rho*rho/lam, j, tuple(triples[i] for i in ids),
                      float(mid), V, rho*rho, lam,eq,l,h)
            if r not in best or result[0]>best[r][0]: best[r]=result
            if low**2 > low*U[0] + 2*h*U[1]:
                nc += 1
            elif not eq and h-l>Fr(1,2**18) and result[0]<1:
                intervals.extend([(l,mid),(mid,h)])
            else:
                fail.append(result)
print("profiles, interior isolated roots, identities, certified boxes, unresolved:",
      num,nroots,nident,nc,len(fail))
for r in sorted(best): print("r =",r,"largest sampled squared ratio:",best[r])
for f in sorted(fail,key=lambda t:-t[0])[:5]: print("uncertified:",f)
```
