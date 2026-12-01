```python
from itertools import combinations
from collections import Counter
from math import comb, factorial
from time import monotonic

start = monotonic()
T = 84
p, q = (0,1), (2,3)
edges = [e for e in combinations(range(5), 2) if e not in (p,q)] + [p,q]
cols = [31 ^ (1<<u) ^ (1<<v) for u,v in edges]

def span(vs):
    a = [0]
    for v in vs:
        if v not in a:
            a += [v^u for u in a]
    return a

rk = [len(span([v for j,v in enumerate(cols) if m>>j&1])).bit_length()-1
      for m in range(1024)]
def cyclic(s, i, j):
    m = s | (256 if i else 0) | (512 if j else 0)
    singles = s | (256 if i==1 else 0) | (512 if j==1 else 0)
    return all(rk[m^(1<<e)] == rk[m] for e in range(10) if singles>>e&1)

# A mask with an ordinary coloop even when both directions are present
# cannot be the ordinary part of any cyclic child.
active = [s for s in range(256) if cyclic(s,2,2)]
basis = cols[-2:]
for v in cols[:8]:
    if v not in span(basis):
        basis.append(v)
coords = [span(basis).index(v) for v in cols[:8]]
assert len(basis) == 5
# Canonicalize restrictions under GL(5,2) fixing p and q pointwise.
keys = {s:1<<33 for s in active}
def images(prefix):
    if len(prefix)==32:
        bits = [1<<prefix[c] for c in coords]
        z = [0]*256
        for s in range(1,256):
            last = s&-s
            z[s] = z[s^last] | bits[last.bit_length()-1]
        for s in active:
            if z[s] < keys[s]:
                keys[s] = z[s]
        return
    for v in range(1,32):
        if v not in prefix:
            images(prefix + [v^u for u in prefix])
images(span(cols[-2:]))
rep = {}
for s in active:
    rep.setdefault(keys[s], s)
reps = sorted(rep.values(),key=lambda s:(s.bit_count(),s))
N = len(reps)
ix = {s:reps.index(rep[keys[s]]) for s in active}
sub = [list(Counter(ix[t] for t in active if t!=s and t&s==t).items()) for s in reps]
types = {(a,b):[(cyclic(s,a,b),s.bit_count()-rk[s | (256 if a else 0) | (512 if b else 0)])
                 for s in reps] for a in range(3) for b in range(3)}
assert reps[-1]==255
print("active masks / restriction isomorphism classes",len(active),N,flush=True)

n = T+8
width = 2*n+factorial(n).bit_length()+3
B = 1<<width
mask, half = B-1, B//2
def unpack(v,k):
    out = []
    for _ in range(k):
        c = v&mask
        if c>=half:
            c -= B
        out.append(c)
        v = (v-c)>>width
    assert not v
    return out

def signedH(u,r):
    c = unpack(u,r+1)
    h = []
    v = 0
    for k in range((r+1)//2):
        v += c[r-k]-c[k]
        h.append(v)
    out = 0
    for w in h+(h[::-1] if r%2==0 else h[-2::-1]):
        out = (out<<width)+w
    return out

def gamma(h):
    d = len(h)-1
    g = []
    for k in range(d//2+1):
        g.append(h[k]-sum(c*comb(d-2*j,k-j) for j,c in enumerate(g)))
    assert min(g)>0 and h==h[::-1]
    return g

def accumulate(dst,src,w):
    for k,v in enumerate(src):
        dst[k] += w*v

binom = [[comb(i,k) for k in range(i+1)] for i in range(T+1)]
hist, results = [], {}
for b in range(T//2+1):
    row, zrow = [], []
    for a in range(T-b+1):
        pb, pa = [0]*N, [0]*N
        for l in range(b):
            accumulate(pb,hist[l][a],binom[b][l])
        for k in range(a):
            accumulate(pa,zrow[k],binom[a][k])
        hs, zs = [], []
        for t,(ok,off) in enumerate(types[min(a,2),min(b,2)]):
            u = sum(w*hs[h] for h,w in sub[t])
            r = off+a+b
            v = (1 if r==0 else signedH(pa[t]+pb[t]+u,r)) if ok else 0
            hs.append(v)
            zs.append(u+v)
        zrow.append(zs)
        row.append([u+v for u,v in zip(pa,zs)])
        if a>=b>=1 and a+b>=8:
            r = a+b+3
            g = gamma(unpack((-1)**r*hs[-1],r))
            assert g[0] == 17*a*b+14*(a+b)+6
            results[a,b] = g
    hist.append(row)
del hist,row,zrow
print("exact gamma polynomials",len(results),"elapsed",round(monotonic()-start,1),flush=True)

def sign_at(g,p,k):
    # Sign of g(-p/2^k), clearing the positive denominator.
    v,shift = g[-1],0
    for c in g[-2::-1]:
        shift += k
        v = (c<<shift)-v*p
    return (v>0)-(v<0)

def witnesses(t,gs,level):
    # Seek the same d+1 alternating signs for EVERY split, starting at 0.
    d = len(gs[0])-1
    ans = [(0,0)]
    sign = 1
    for e in range(-t-6,17):
        for s in range(1<<level,2<<level):
            k = max(0,level-e)
            p = s<<max(0,e-level)
            j = min(k,(p&-p).bit_length()-1)
            p,k = p>>j,k-j
            if all(sign_at(g,p,k)==-sign for g in gs):
                ans.append((p,k))
                sign = -sign
                if len(ans)==d:
                    return ans+[None]  # The last common sign is at -infinity.
    return None

certified = 0
ratio_bad = 0
ratio_tests = 0
for t in range(8,T+1):
    m = t//2
    gs = [results[t-b,b] for b in dict.fromkeys([m,1]+list(range(2,m+1)))]
    for level in (1,3,5,7):
        w = witnesses(t,gs,level)
        if w is not None:
            break
    if w is None:
        print("NO COMMON GRID",t,flush=True)
        continue
    certified += m
    if t in (8,36,60,T):
        print("total",t,"splits",m,"degree",len(gs[0])-1,"grid level",level,
              "extreme/balanced g0",gs[1][0],gs[0][0],
              "witnesses (p,k) for -p/2^k" if t==8 else "",
              w if t==8 else "",flush=True)
    for b in range(1,m):
        u,v = results[t-b,b],results[t-b-1,b+1]
        for j in range(1,len(u)):
            ratio_tests += 1
            if v[j]*u[j-1]>=u[j]*v[j-1]:
                if ratio_bad<3:
                    print("ratio not strictly decreasing",t,b,j)
                ratio_bad += 1
print("certified cases",certified,"of",len(results),
      "adjacent gamma-ratio nondecreases",ratio_bad,"of",ratio_tests,
      "seconds",round(monotonic()-start,2))
```
