```python
from itertools import combinations
from collections import Counter
from math import comb, factorial
from time import monotonic

start = monotonic()
T = 100
p, q = (0, 1), (2, 3)
edges = [e for e in combinations(range(5), 2) if e not in (p, q)] + [p, q]
cols = [31 ^ (1 << u) ^ (1 << v) for u, v in edges]

def rank(m):
    piv = [0]*5
    for j, v in enumerate(cols):
        if m >> j & 1:
            while v:
                k = v.bit_length()-1
                if not piv[k]:
                    piv[k] = v
                    break
                v ^= piv[k]
    return sum(map(bool, piv))

rk = [rank(m) for m in range(1024)]
def state(s, a, b):
    supp = s | (256 if a else 0) | (512 if b else 0)
    singles = s | (256 if a == 1 else 0) | (512 if b == 1 else 0)
    ok = all(rk[supp] == rk[supp^(1<<j)] for j in range(10) if singles>>j&1)
    return (ok, s.bit_count()-rk[supp]) if ok else (False, 0)

# Merge precisely when the recursion data agree, without using any presumed symmetry.
active = sorted((s for s in range(256) if state(s,2,2)[0]), key=int.bit_count)
classes, ix, sub, states = {}, {}, [], []
for s in active:
    child = tuple(sorted(Counter(ix[t] for t in ix if (t&s)==t).items()))
    st = tuple(state(s,i,j) for i in range(3) for j in range(3))
    key = st, child
    if key not in classes:
        classes[key] = len(sub)
        sub.append(child)
        states.append(st)
    ix[s] = classes[key]
N = len(sub)
types = list(zip(*states))
n = T+8
width = 2*n+factorial(n).bit_length()+3
B = 1<<width
mask, half = B-1, B//2

def unpack(v,k):
    cs = []
    for _ in range(k):
        c = v & mask
        if c >= half:
            c -= B
        cs.append(c)
        v = (v-c)>>width
    assert not v
    return cs

def signedH(u,r):
    c = unpack(u,r+1)
    h, v = [], 0
    for k in range((r+1)//2):
        v += c[r-k]-c[k]
        h.append(v)
    out = 0
    for w in h+(h[::-1] if r%2==0 else h[-2::-1]):
        out = (out<<width)+w
    return out

bn = [[comb(i,k) for k in range(i+1)] for i in range(n+1)]
def gamma(h):
    d = len(h)-1
    assert h == h[::-1]
    g = []
    for k in range(d//2+1):
        g.append(h[k]-sum(c*bn[d-2*j][k-j] for j,c in enumerate(g)))
    assert min(g)>0
    return g

def plus(dst,src,w):
    for j,v in enumerate(src):
        dst[j] += w*v

hist, results = [], {}
for b in range(T//2+1):
    row, zrow = [], []
    for a in range(T-b+1):
        pa, pb = [0]*N, [0]*N
        for l in range(b):
            plus(pb,hist[l][a],bn[b][l])
        for k in range(a):
            plus(pa,zrow[k],bn[a][k])
        hs, zs = [], []
        for j,(ok,off) in enumerate(types[3*min(2,a)+min(2,b)]):
            u = sum(w*hs[h] for h,w in sub[j])
            r = off+a+b
            v = (1 if r==0 else signedH(pa[j]+pb[j]+u,r)) if ok else 0
            hs.append(v)
            zs.append(u+v)
        zrow.append(zs)
        row.append([u+v for u,v in zip(pa,zs)])
        if a>=b>=1 and a+b>=8:
            r = a+b+3
            g = gamma(unpack((-1)**r*hs[ix[255]],r))
            assert g[0] == 17*a*b+14*(a+b)+6
            results[a,b] = g
    for old in hist:
        del old[T-b+1:]
    hist.append(row)
del hist,row,zrow
print("exact polynomials:",len(results),"recursion classes:",N,"seconds:",round(monotonic()-start,1),flush=True)

def sgn(g,p,k):
    v,shift = g[-1],0
    for c in g[-2::-1]:
        shift += k
        v = (c<<shift)-v*p
    return (v>0)-(v<0)

def grid(t,level):
    for e in range(-t-8,20):
        for s in range(1<<level,2<<level):
            k = max(0,level-e)
            p = s<<max(0,e-level)
            j = min(k,(p&-p).bit_length()-1)
            yield p>>j,k-j

def common(t,gs):
    d = len(gs[0])-1
    for level in (1,3,5,7):
        found, sign = 0,1
        for p,k in grid(t,level):
            if all(sgn(g,p,k)==-sign for g in gs):
                found += 1
                sign = -sign
                if found==d-1:
                    return level
    return None

def brackets(g,t):
    # Disjoint dyadic intervals for all zeros of g(-y), in increasing y.
    for level in (2,4,6):
        out = []
        lastp,lastk,lasts = 0,0,1
        for p,k in grid(t,level):
            s = sgn(g,p,k)
            if not s:
                continue
            if s != lasts:
                K = max(k,lastk)
                lo,hi = lastp<<(K-lastk),p<<(K-k)
                for _ in range(15):
                    mid = lo+hi
                    K += 1
                    lo,hi = lo<<1,hi<<1
                    z = sgn(g,mid,K)
                    if z==lasts:
                        lo = mid
                    elif z==-lasts:
                        hi = mid
                    else:
                        lo=hi=mid
                        break
                out.append((lo,hi,K))
            lastp,lastk,lasts = p,k,s
            if len(out)==len(g)-1:
                return out
    raise ArithmeticError(("missing Eulerian brackets",t))

E = {1:[1]}
for m in range(2,T+4):
    prev = E[m-1]
    E[m] = [(j+1)*(prev[j] if j<len(prev) else 0)
            + ((2*m-4*j)*prev[j-1] if j else 0) for j in range((m-1)//2+1)]

# Does the explicit Eulerian polynomial A_(r-1) strictly interlace H?
# In gamma coordinates the j-th Eulerian root from zero must have sign
# (-1)^j under H. Signs at BOTH ends of each bracket, together with the
# known degrees, suffice: all the H roots are then forced outside brackets.
good, other, counts, misses = 0, 0, Counter(), []
for t in range(8,T+1):
    r = t+3
    order = list(dict.fromkeys([t//2,1]+list(range(2,t//2+1))))
    gs = [results[t-b,b] for b in order]
    br = brackets(E[r-1],t)
    unresolved = []
    for b,g in zip(order,gs):
        for j,(lo,hi,k) in enumerate(br,1):
            needed = (-1)**j
            if sgn(g,lo,k)!=needed or sgn(g,hi,k)!=needed:
                unresolved.append(b)
                if len(misses)<8:
                    misses.append((t,b,j,sgn(g,lo,k),sgn(g,hi,k),needed))
                break
        else:
            good += 1
    if unresolved:
        lev = common(t,gs)
        assert lev is not None, ("no shared separators",t)
        counts[lev] += 1
        other += len(unresolved)
    if t in (8,16,36,60,84,T):
        print("total",t,"Eulerian-certified",len(gs)-len(unresolved),"of",len(gs),
              "extreme/balanced constants",gs[1][0],gs[0][0],flush=True)

print("Eulerian interlacer certificates",good,"other sign-grid certificates",other,
      "grid levels by total",dict(counts),"first Eulerian bracket misses",misses,
      "elapsed",round(monotonic()-start,1))
```
