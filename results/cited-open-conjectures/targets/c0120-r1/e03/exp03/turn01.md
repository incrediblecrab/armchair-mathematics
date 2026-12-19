```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, factorial
from fractions import Fraction
import numpy as np

n, H = 8, 5
E = tuple(256**i for i in range(n))
Z = (0,)*n
def pack(a):
    return sum(x*e for x,e in zip(a,E))
def unpack(t):
    a = []
    for _ in E:
        x = (t+128)%256-128
        a.append(x)
        t = (t-x)//256
    assert t == 0
    return tuple(a)

edges = [(i,j) for i in range(0,n,2) for j in (i-1,i+1) if 0 <= j < n]
def character(d):
    I = [i for i,x in enumerate(d) if x]
    b = [-x for x in d]
    for i,j in edges:
        b[i] += d[j]
    terms = []
    for bits in product(range(2),repeat=len(I)):
        s = dict(zip(I,bits))
        if any(s[i]>s[j] for i,j in edges if i in s and j in s):
            continue
        a = b.copy()
        for i,j in edges:
            a[i] -= s.get(j,0)
            a[j] += s.get(i,0)
        terms.append(tuple(a))
    return terms

def mul(a,b):
    c = Counter()
    for u,x in a.items():
        for v,y in b.items():
            c[u+v] += x*y
    return c

# Each mutation is at a source, so the exchange numerator is 1 + product(neighbors).
d = [tuple(-int(i==j) for j in range(n)) for i in range(n)]
Y = [Counter({e:1}) for e in E]
for i in (0,2,4,6,1,3,5,7)*2:
    nei = [j for j in (i-1,i+1) if 0 <= j < n]
    di = tuple(max(0,sum(d[j][t] for j in nei))-d[i][t] for t in range(n))
    assert set(di) <= {0,1}
    yi = Counter(map(pack,character(di)))
    rhs = Counter({0:1})
    for j in nei:
        rhs = mul(rhs,Y[j])
    rhs[0] += 1
    assert mul(Y[i],yi) == rhs
    d[i],Y[i] = di,yi
F = [character(d[i]) for i in (2,3,4,5)]
keys = [[pack(a) for a in f] for f in F]
print("exchange identities verified: 16; factor supports and term counts:",
      [(tuple(i+1 for i,x in enumerate(d[t]) if x),len(f))
       for t,f in zip((2,3,4,5),F)], flush=True)

W = np.array(list(product((-1,0,1), repeat=n)),dtype=np.int16)
scores = [W @ np.array(f,dtype=np.int16).T for f in F]
valid = np.ones(len(W),dtype=bool)
for s in scores:
    valid &= ((s==s.min(axis=1)[:,None]).sum(axis=1)==1)
print("weights screened, unique-minimum weights:",len(W),int(valid.sum()),flush=True)

def unit():
    return [{0:1}]+[{} for _ in range(H)]
def conv(a,b):
    c = [{} for _ in range(H+1)]
    for h,ah in enumerate(a):
        if not ah:
            continue
        for g in range(H-h+1):
            dest = c[h+g]
            for u,x in ah.items():
                for v,y in b[g].items():
                    t = u+v
                    dest[t] = dest.get(t,0)+x*y
    return c

def local_table(r):
    p, vertex = unit(),0
    for ks,S in zip(keys,scores):
        s = S[r]
        t = int(s.argmin())
        vertex += ks[t]
        f = [{} for _ in range(H+1)]
        for k,h in zip(ks,(s-s[t]).tolist()):
            if h<=H:
                u = k-ks[t]
                f[h][u] = f[h].get(u,0)+1
        p = conv(p,f)
    assert p[0] == {0:1}
    p[0] = {}
    power = unit()
    tab = {}
    for k in range(H+1):
        for layer in power:
            for u,x in layer.items():
                tab.setdefault(u,[0]*(H+1))[k] = x
        if k<H:
            power = conv(power,p)
    return vertex,{u:tuple(a) for u,a in tab.items()}

zero = (0,)*(H+1)
def ev(a,m):
    return sum(x*comb(m,k) for k,x in enumerate(a) if x and k<=m)
@lru_cache(None)
def values(a):
    return tuple(ev(a,m) for m in range(2*H+1))
@lru_cache(None)
def certify(l,c,r):
    # D has degree <=10. Its forward differences at s are its exact
    # coefficients in the basis binom(m-s,k), nonnegative for integer m>=s.
    row = [y*y-x*z for x,y,z in zip(values(l),values(c),values(r))]
    diff = []
    while row:
        diff.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    lead = next((x for x in reversed(diff) if x),0)
    if lead<0:
        m = 1
        while ev(c,m)**2 >= ev(l,m)*ev(r,m):
            m *= 2
        return lead,-1,m
    s = 0
    while min(diff)<0:
        if diff[0]<0:
            return lead,-1,s
        for k in range(len(diff)-1):
            diff[k] += diff[k+1]
        s += 1
    return lead,s,None

def degree(a):
    return next((k for k in range(H,-1,-1) if a[k]),-1)
def search():
    vertices = set()
    counts = Counter()
    signs = Counter()
    shifts = Counter()
    closest = None
    closest_info = None
    w0 = (0,1,-1,0,0,1,-1,0)
    for row in np.flatnonzero(valid):
        w = tuple(map(int,W[row]))
        v,T = local_table(row)
        vertices.add(v)
        counts["window offset instances"] += len(T)
        local = Counter()
        for left,l in T.items():
            for j,e in enumerate(E,1):
                r = T.get(left+2*e)
                if r is None:
                    continue
                mid = left+e
                c = T.get(mid,zero)
                dl,dc,dr = degree(l),degree(c),degree(r)
                local["neighbor pairs"] += 1
                local["degree comparison "+str((2*dc>dl+dr)-(2*dc<dl+dr))] += 1
                lead,s,m = certify(l,c,r)
                signs[(lead>0)-(lead<0)] += 1
                if m is not None:
                    alpha = tuple(m*x+y for x,y in zip(unpack(v),unpack(mid)))
                    print("WITNESS: w,v,delta,j,m,alpha,coeffs:",
                          w,unpack(v),unpack(mid),j,m,alpha,tuple(ev(a,m) for a in (l,c,r)))
                    return
                shifts[s] += 1
                if 2*dc == dl+dr:
                    num = c[dc]**2*factorial(dl)*factorial(dr)
                    den = l[dl]*r[dr]*factorial(dc)**2
                    if closest is None or num*closest.denominator < den*closest.numerator:
                        closest = Fraction(num,den)
                        closest_info = (w,unpack(v),unpack(mid),j,(l,c,r))
        counts.update(local)
        if w == w0:
            print("specified w: vertex, offset count, tests:",unpack(v),len(T),dict(local))
    print("distinct vertices:",len(vertices),"; counts:",dict(counts))
    print("actual leading signs of D:",dict(signs),"; all-m certificate shifts:",dict(shifts))
    print("distinct ordered polynomial triples:",certify.cache_info().currsize)
    print("minimum finite limiting ratio, w/v/delta/j/binomial coefficient rows:",closest,closest_info)
search()
```
