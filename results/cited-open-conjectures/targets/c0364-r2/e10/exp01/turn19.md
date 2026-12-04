```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np

start = monotonic()

def tableaux(a, b, c, limit=4, words=False):
    # Ordinary LR tableaux of c/a, read right-to-left, top-to-bottom.
    n = len(a)
    out = []
    if sum(a)+sum(b)!=sum(c) or any(x>z or y>z for x,y,z in zip(a,b,c)):
        return out if words else 0
    cells = [(i,j) for i in range(n) for j in range(c[i]-1,a[i]-1,-1)]
    loc = {p:k for k,p in enumerate(cells)}
    up = [loc.get((i-1,j),-1) for i,j in cells]
    right = [loc.get((i,j+1),-1) for i,j in cells]
    entry = [-1]*len(cells)
    used = [0]*n
    count = 0
    def dfs(k):
        nonlocal count
        if k==len(cells):
            count += 1
            if words: out.append(''.join(str(1+x) for x in entry))
            return
        lo = 1+entry[up[k]] if up[k]>=0 else 0
        hi = entry[right[k]] if right[k]>=0 else cells[k][0]
        for x in range(lo,hi+1):
            if used[x]==b[x] or (x and used[x]==used[x-1]): continue
            used[x] += 1
            entry[k] = x
            dfs(k+1)
            used[x] -= 1
            if count>=limit: return
    dfs(0)
    return out if words else count

# Compute genuine Horn facets by independent small Grassmannian LR counts.
horn = []
for r in range(1,8):
    ss = list(combinations(range(8),r))
    aa = [tuple(reversed([x-i for i,x in enumerate(I)])) for I in ss]
    w = list(map(sum,aa))
    bm = [sum(1<<j for j in I) for I in ss]
    for i,j,k in combinations_with_replacement(range(len(ss)),3):
        if w[i]+w[j]+w[k]!=r*(8-r): continue
        dual = tuple(8-r-z for z in reversed(aa[k]))
        if tableaux(aa[i],aa[j],dual,2)==1:
            horn.extend((x,y,z,r) for x,y,z in sorted(set(permutations((bm[i],bm[j],bm[k])))))
assert len(horn)==8499
I,J,K,ranks = np.asarray(horn,dtype=np.int16).T
inc = np.array([[(m>>j)&1 for j in range(8)] for m in range(256)],dtype=np.int16)
def parts(m):
    return tuple((m>>j).bit_count() for j in range(8))
def cost(m):
    b = [0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
rev = [int(f'{m:07b}'[::-1],2) for m in range(128)]
W = list(map(parts,range(128)))
C = list(map(cost,range(128)))
def cat(p): return p[0]|(p[1]<<7)|(p[2]<<14)
def orbit(p):
    return set(permutations(p)) | set(permutations(tuple(rev[m] for m in p)))
@lru_cache(None)
def projections(w):
    s = inc@np.array(w,dtype=np.int16)
    return s[I],s[J],s[K]
def margins(ws,t):
    return projections(ws[0])[0]+projections(ws[1])[1]+projections(ws[2])[2]-t*ranks
def lr_triple(ws,t):
    b,a,z = sorted(ws,key=lambda w:(sum(w),w))
    return a,b,tuple(t-x for x in reversed(z))
ps = [p for p in combinations_with_replacement(range(128),3) if p<=tuple(sorted(rev[m] for m in p))]
assert len(ps)==179736
target = [(p,21-sum(C[m] for m in p)) for p in ps if sum(C[m] for m in p)<=11]
tm = np.array([cat(p) for p,d in target],dtype=np.int32)
ds = np.array([d for p,d in target],dtype=np.int16)

# A four-hive seed s transfers to b whenever its gaps fit and every
# integer Horn margin of b dominates the corresponding margin of s:
# the Horn inequalities and saturation give an integer hive of b-s.
# Scan ALL binary-gap seeds, including non-strict and lower-dimensional ones.
N = 1<<21
height = np.full(N,255,dtype=np.uint8)
seeds = []
stats = Counter()
bounded = Counter()
best = {}
example = {}
def test_strict(d,e,ws,t,hv):
    if hv.min()<=0: return
    bounded[d,e,"strict"] += 1
    tri = lr_triple(ws,t)
    key = d,e
    lim = best.get(key,24)
    v = tableaux(*tri,limit=lim)
    if v<4: bounded[d,e,"below four"] += 1
    if key not in best or v<best[key]:
        best[key] = v
        example[key] = (tri,tuple(tableaux(*tri,limit=4,words=True)))
for p in ps:
    ws = tuple(W[m] for m in p)
    size = sum(map(sum,ws))
    if size%8: continue
    t = size//8
    v = margins(ws,t)
    d = 21-sum(C[m] for m in p)
    if d>=10:
        bounded[d,0,"trace"] += 1
        test_strict(d,0,ws,t,v)
    if v.min()<0: continue
    c = tableaux(*lr_triple(ws,t))
    assert c>=1
    stats["feasible binary seed classes"] += 1
    if c<4: continue
    stats["four-tableau seed classes"] += 1
    radius = int(v.max())
    for q in sorted(orbit(p)):
        k = cat(q)
        assert height[k]==255
        height[k] = radius
        seeds.append((q,k,radius,t))
def subset_or_min(a,do_or):
    for j in range(21):
        t = 1<<j
        z = a.reshape(-1,2*t)
        if do_or: np.bitwise_or(z[:,t:],z[:,:t],out=z[:,t:])
        else: np.minimum(z[:,t:],z[:,:t],out=z[:,t:])
subset_or_min(height,False)
dep = height[tm]
finite = dep[dep<255]
assert len(finite)
h = int(finite.max())
print("Binary-gap four-hive seed search:",dict(stats),"oriented seeds",len(seeds),
      "high-dimension gap classes",len(target),"seconds",round(monotonic()-start,1),flush=True)
print("Exact minimum uniform Horn depth sufficient by a binary seed; 255 means no fitting binary seed:",
      dict(sorted(Counter(map(int,dep)).items())),"common finite depth",h,flush=True)

# Stronger test: allow ONE arbitrary named Horn margin to be just 1.
# For each facet F and pattern p, the OR below records an actual seed
# supported inside p with max margin <=h and F-margin <=1.
usable = [(q,k,t) for q,k,a,t in seeds if a<=h]
nb = (len(horn)+63)//64
packed = np.zeros((len(usable),nb),dtype='<u8')
bytes_view = packed.view(np.uint8)
seedmask = np.array([k for q,k,t in usable],dtype=np.int32)
for i,(q,k,t) in enumerate(usable):
    g = margins(tuple(W[m] for m in q),t)
    assert g.min()>=0 and g.max()<=h
    b = np.packbits(g<=1,bitorder="little")
    bytes_view[i,:len(b)] = b
cnt = np.zeros(len(target),dtype=np.int32)
pop = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
zz = np.empty(N,dtype=np.uint64)
for j in range(nb):
    zz.fill(0)
    zz[seedmask] = packed[:,j]
    subset_or_min(zz,True)
    cnt += pop[zz[tm].view(np.uint8).reshape(-1,8)].sum(axis=1,dtype=np.int32)
for d in range(10,22):
    sel = ds==d
    print("Dimension",d,"classes",int(sel.sum()),"uniform-depth histogram",
          dict(sorted(Counter(map(int,dep[sel])).items())),"all-but-one guarantee",
          int(np.sum(cnt[sel]==len(horn))),"certified (pattern,single-shallow-facet) pairs",
          int(cnt[sel].sum()),"/",int(sel.sum())*len(horn),flush=True)
print("First patterns with no fitting seed:",[p for (p,d),a in zip(target,dep) if a==255][:12],
      "seconds",round(monotonic()-start,1),flush=True)

# Direct check just outside the binary box. Positive gaps are 1 except
# one specified gap equal to 2. Assignments related by a stabilizer may
# both occur; the underlying gap patterns are canonical.
@lru_cache(None)
def increase(m,j):
    return tuple(x+int(i<=j) for i,x in enumerate(W[m]))
complete = True
done = 0
for p,d in target:
    if monotonic()-start>263:
        complete = False
        break
    ws0 = tuple(W[m] for m in p)
    n0 = sum(map(sum,ws0))
    j = (-n0-1)%8
    if j<7:
        for i,m in enumerate(p):
            if not m>>j&1: continue
            ws = list(ws0)
            ws[i] = increase(m,j)
            t = (n0+j+1)//8
            bounded[d,1,"trace"] += 1
            test_strict(d,1,ws,t,margins(ws,t))
    done += 1
print("Direct tableaux: single-gap-increment pass complete?",complete,
      "patterns processed",done,"/",len(target),flush=True)
for d in range(10,22):
    print("Dimension",d,"(trace-compatible, strict, strict with fewer than four, min capped at 24) for excess 0 then 1:",
          [(bounded[d,e,"trace"],bounded[d,e,"strict"],bounded[d,e,"below four"],best.get((d,e))) for e in (0,1)])
if example:
    k = min(example,key=lambda k:(best[k],-k[0],k[1]))
    print("Smallest observed strict count (24 means >=24):",best[k],"dimension and excess",k,
          "LR triple and four row-reading words:",example[k])
print("Seconds",round(monotonic()-start,1))
```
