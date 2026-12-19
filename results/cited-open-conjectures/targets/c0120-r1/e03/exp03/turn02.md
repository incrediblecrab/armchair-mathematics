```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb, factorial
from fractions import Fraction
from time import monotonic
import numpy as np

start = monotonic()
H = 5
E = tuple(256**i for i in range(8))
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

edges = [(i,j) for i in (0,2,4,6) for j in (i-1,i+1) if 0<=j<8]
def character(d):
    I = [i for i in range(8) if d[i]]
    base = [-x for x in d]
    for i,j in edges:
        base[i] += d[j]
    terms = []
    for bits in product(range(2),repeat=len(I)):
        s = dict(zip(I,bits))
        if any(s[i]>s[j] for i,j in edges if i in s and j in s):
            continue
        a = base.copy()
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

d = [tuple(-int(i==j) for j in range(8)) for i in range(8)]
Y = [Counter({e:1}) for e in E]
for i in (0,2,4,6,1,3,5,7)*2:
    nei = [j for j in (i-1,i+1) if 0<=j<8]
    di = tuple(max(0,sum(d[j][t] for j in nei))-d[i][t] for t in range(8))
    assert set(di)<={0,1}
    yi = Counter(map(pack,character(di)))
    rhs = {0:1}
    for j in nei:
        rhs = mul(rhs,Y[j])
    rhs[0] += 1
    assert mul(Y[i],yi)==rhs
    d[i],Y[i] = di,yi

F = [character(d[i]) for i in (2,3,4,5)]
K = [[pack(a) for a in f] for f in F]
W = np.array(list(product((-1,0,1),repeat=8)),dtype=np.int16)
S = [W @ np.array(f,dtype=np.int16).T for f in F]
for s in S:
    s -= s.min(axis=1,keepdims=True)
valid = np.flatnonzero(np.logical_and.reduce([(s==0).sum(axis=1)==1 for s in S]))
groups = defaultdict(list)
for r in valid.tolist():
    groups[sum(k[s[r].argmin()] for k,s in zip(K,S))].append(r)
w0 = (0,1,-1,0,0,1,-1,0)
r0 = int(np.flatnonzero((W==w0).all(axis=1))[0])
assert r0 in valid
# Take one weight per vertex before revisiting any vertex. Within each
# vertex prefer weights exposing many terms at height one.
richness = sum((s==1).sum(axis=1) for s in S)
buckets = [sorted(rs,key=lambda r:(-int(richness[r]),r)) for rs in groups.values()]
order = [r0]+[rs[t] for t in range(max(map(len,buckets))) for rs in buckets
              if t<len(rs) and rs[t]!=r0]
print("16 exchange identities verified; factor sizes",list(map(len,F)),
      "; ternary weights / accepted / distinct vertices",len(W),len(valid),len(groups),flush=True)

def unit():
    return [{0:1}]+[{} for _ in range(H)]
def conv(a,b):
    out = [{} for _ in range(H+1)]
    for h,ah in enumerate(a):
        if not ah:
            continue
        for g,bg in enumerate(b[:H+1-h]):
            if not bg:
                continue
            dst = out[h+g]
            for u,x in ah.items():
                for v,y in bg.items():
                    z = u+v
                    dst[z] = dst.get(z,0)+x*y
    return out

def table(r):
    p,v = unit(),0
    for keys,s in zip(K,S):
        a = keys[s[r].argmin()]
        v += a
        f = [{} for _ in range(H+1)]
        for z,h in zip(keys,s[r].tolist()):
            if h<=H:
                f[h][z-a] = f[h].get(z-a,0)+1
        p = conv(p,f)
    assert p[0]=={0:1}
    p[0] = {}
    power = unit()
    tab = {}
    for k in range(H+1):
        for layer in power:
            for z,c in layer.items():
                if z not in tab:
                    tab[z] = [0]*6
                tab[z][k] = c
        if k<H:
            power = conv(power,p)
    return v,{z:tuple(c) for z,c in tab.items()}

zero = (0,)*6
def ev(a,m):
    return sum(x*comb(m,k) for k,x in enumerate(a) if x and k<=m)
@lru_cache(maxsize=32768)
def features(a):
    deg = max((i for i,x in enumerate(a) if x),default=-1)
    return deg,tuple(ev(a,m) for m in range(11))
@lru_cache(maxsize=65536)
def cert(l,c,r):
    dl,L = features(l)
    dc,C = features(c)[0],features(c)[1]
    dr,R = features(r)
    row = [y*y-x*z for x,y,z in zip(L,C,R)]
    diff = []
    while row:
        diff.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    lead = next((x for x in reversed(diff) if x),0)
    if lead<0:
        m = 1
        while ev(c,m)**2 >= ev(l,m)*ev(r,m):
            m *= 2
        return -1,-1,m,0,0
    # Certify all integers, not just eventual positivity: check m<s
    # directly, then use nonnegative Newton coefficients based at s.
    for s in range(33):
        if diff[0]<0:
            return int(lead>0),-1,s,0,0
        if min(diff)>=0:
            break
        for i in range(10):
            diff[i] += diff[i+1]
    else:
        s = -1
    num = den = 0
    if dc>=0 and 2*dc==dl+dr:
        num = c[dc]**2*factorial(dl)*factorial(dr)
        den = l[dl]*r[dr]*factorial(dc)**2
    return int(lead>0),s,None,num,den

def run():
    tested,vertices,offsets = 0,set(),0
    signs,shifts,degreecmp = Counter(),Counter(),Counter()
    best_n,best_d,example = 0,0,None
    for row in order[:96]:
        if tested and monotonic()-start>140:
            break
        w = tuple(map(int,W[row]))
        v,T = table(row)
        local = Counter()
        for u,l in T.items():
            for j,e in enumerate(E,1):
                r = T.get(u+2*e)
                if r is None:
                    continue
                c = T.get(u+e,zero)
                dl,dc,dr = features(l)[0],features(c)[0],features(r)[0]
                local[(2*dc>dl+dr)-(2*dc<dl+dr)] += 1
                lead,s,m,num,den = cert(l,c,r) if l<=r else cert(r,c,l)
                signs[lead] += 1
                shifts[s] += 1
                if m is not None:
                    alpha = tuple(m*x+y for x,y in zip(unpack(v),unpack(u+e)))
                    abc = tuple(ev(a,m) for a in (l,c,r))
                    print("WITNESS w,v,delta,j,m,alpha,coeffs,D:",w,unpack(v),
                          unpack(u+e),j,m,alpha,abc,abc[1]**2-abc[0]*abc[2],flush=True)
                    return
                if den and (not best_d or num*best_d<best_n*den):
                    best_n,best_d = num,den
                    example = (w,unpack(v),unpack(u+e),j,(l,c,r))
        degreecmp.update(local)
        tested += 1
        vertices.add(v)
        offsets += len(T)
        if row==r0:
            print("specified w: vertex, offsets, degree-comparison counts",
                  unpack(v),len(T),dict(local),flush=True)
    print("order prefix / distinct vertices / offset instances / neighbor pairs",
          tested,len(vertices),offsets,sum(signs.values()))
    print("degree comparisons (2dc versus dl+dr)",dict(degreecmp),
          "; signs of actual D leading term",dict(signs))
    print("all-integer certificate shift counts (-1 means unresolved)",dict(shifts))
    if best_d:
        print("smallest finite limiting ratio",Fraction(best_n,best_d),
              "; w,v,delta,j,three binomial-basis rows",example)
    print("elapsed seconds",int(monotonic()-start),flush=True)
run()
```
