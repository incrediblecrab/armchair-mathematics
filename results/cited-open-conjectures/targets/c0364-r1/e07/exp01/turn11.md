```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
import hashlib, time
import numpy as np

start = time.monotonic()

# Target the unresolved Weyl facet lambda_1+mu_1-nu_1=1.
# Use the LR-tableau version of its one-defect charts. When mu_1>mu_2,
# the first skew row uses all but one 1. The row q+1 of the remaining 1
# indexes the chart. Deleting the first row and that 1 gives exactly the
# rank-seven LR fiber (lambda_tail+e_q, mu_tail; nu_tail). Reinsertion is
# valid iff lambda_q>lambda_{q+1}; ballot for 1,2 holds since mu_1-1>=mu_2.
# This gives disjoint charts and does not assume off-wall factorization.

def sides(n):
    V = [(i,j) for j in range(n+1) for i in range(n+1-j)]
    ix = {p:k for k,p in enumerate(V)}
    edges = defaultdict(list)
    def tri(a,b,c):
        for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
            edges[tuple(sorted((ix[p],ix[q])))].append(ix[t])
    for i,j in V:
        if i+j<n: tri((i,j),(i+1,j),(i,j+1))
        if i+j<n-1: tri((i+1,j),(i,j+1),(i+1,j+1))
    rh = [(*e,*t) for e,t in sorted(edges.items()) if len(t)==2]
    R = np.zeros((len(rh),len(V)),dtype=np.int16)
    for k,(a,b,c,d) in enumerate(rh): R[k,[a,b,c,d]]=[1,1,-1,-1]
    paths = [[ix[(i,0)] for i in range(n+1)],
             [ix[(n-i,i)] for i in range(n+1)],
             [ix[(0,i)] for i in range(n+1)]]
    inner = [ix[(i,j)] for i,j in V if min(i,j,n-i-j)>0]
    return V,R,paths,inner

def asmask(bs):
    return sum(1<<int(i) for i in np.flatnonzero(bs))

V,R,paths,inner = sides(7)
x,y = np.array(V).T
heights = set()
for p in range(8):
    for t in (x,y,x+y):
        heights.add(tuple(np.minimum(0,t-p)))
for a,b in V:
    for s in (-1,1):
        heights.add(tuple(np.minimum(np.minimum(0,s*(x-a)),s*(b-y))))
seeds = []
for h in sorted(heights):
    h = np.asarray(h)
    sl = R@h
    assert min(sl)>=0
    if not any(sl): continue
    l,m,n = [np.diff(h[t]) for t in paths]
    assert all(np.all(t[:-1]>=t[1:]) for t in (l,m,n))
    assert l.sum()+m.sum()==n.sum()
    gaps = tuple(asmask(t[:-1]>t[1:]) for t in (l,m,n))
    seeds.append((gaps,asmask(sl>0),l,m,n))

# For deletion of first entries, adjoining index 1 to all three subsets
# of a rank-7 Horn facet gives a rank-8 facet with the identical indexing
# partitions (just a padded zero). Its slack at the rank-7 chart is
# old_slack - 1 + [q in I]. Thus every facet is nonnegative, and an
# equality is possible ONLY at rank 6, omitting q on the lambda side:
# all rank-2 through rank-6 minimizing orbits were excluded in turns 5-8.
# We allow every such possible equality, simultaneously, unless strictness
# of a different rank-8 anti-Weyl inequality forces its slack above 1.
def aw(i,j,N):
    k=i+j-N
    assert 1<=k<=N
    return tuple(int(k<=p) for p in range(1,N))+tuple(-int(i<=p) for p in range(1,N))+tuple(-int(j<=p) for p in range(1,N))
aw8={(i,j):np.array(aw(i,j,8)) for i in range(1,9) for j in range(1,9) if i+j>8}
dom={}
for (i,j),a in aw8.items():
    pairs=set()
    for b in aw8.values():
        d=a-b
        if np.any(d>0):
            pairs.add((asmask(d<0),asmask(d>0)))
    dom[i,j]=tuple(sorted(pairs))
def potential(q,l,m,n):
    supp=n|(l<<7)|(m<<14)
    p=0
    for j in range(8-q,8):
        if not any((neg&supp)==0 and (pos&supp)!=0 for neg,pos in dom[q+1,j+1]):
            p|=1<<(j-1)
    return p

ns=len(seeds); universe=(1<<ns)-1
allow=[[0]*64 for _ in range(3)]
rz=[0]*len(R)
awzero=[[0]*8 for _ in range(8)]
for a,(gs,sl,l,m,n) in enumerate(seeds):
    u=1<<a
    for t,g in enumerate(gs):
        for mask in range(64):
            if g&~mask==0: allow[t][mask]|=u
    for i in range(len(R)):
        if sl>>i&1: rz[i]|=u
    for q in range(1,8):
        for j in range(8-q,8):
            v=int(n[q+j-8]-l[q-1]-m[j-1])
            assert v>=0
            if v==0: awzero[q][j]|=u

# For any compatible seeds, subtract epsilon times the SUM of all their
# boundaries from the chart boundary. This stays in the rational Horn
# cone: the seeds vanish on all possibly tight walls and facets. A hive
# for the difference plus epsilon times the seed sum has all indicated
# rhombi positive. Each binary interior displacement vanishing on the
# other rhombi supplies a two-sided rational perturbation there.
RI=R[:,inner]
bs=np.arange(1<<len(inner),dtype=np.int32)
moves=((bs[:,None]>>np.arange(len(inner)))&1).astype(np.int16)
Z=moves@RI.T
invisible=[]
for i in range(len(R)):
    invisible.append(int.from_bytes(np.packbits(Z[:,i]==0,bitorder="little").tobytes(),"little"))
allmoves=((1<<(1<<len(inner)))-1)^1
@lru_cache(None)
def degree_lower(seedset):
    w=allmoves
    for i,a in enumerate(rz):
        if not (a&seedset):
            w &= invisible[i]
            if not w: return 0
    # Distinct nonzero binary vectors cannot be proportional.
    return min(2,w.bit_count())
@lru_cache(None)
def tight_filter(q,p):
    a=universe
    for j in range(1,8):
        if p>>(j-1)&1: a &= awzero[q][j]
    return a
@lru_cache(None)
def cost(m):
    return sum(all(not(m>>k&1) for k in range(i,j)) for i,j in combinations(range(8),2))

def classes(l,m,n):
    assert m&1
    qs=[q for q in range(1,8) if l>>(q-1)&1]
    if len(qs)>=4: return 4,None
    lower=[]
    for q in qs:
        mask=l>>1
        if q>=2: mask &= ~(1<<(q-2))
        if q<=6: mask |= 1<<(q-1)
        p=potential(q,l,m,n)
        a=allow[0][mask]&allow[1][m>>1]&allow[2][n>>1]&tight_filter(q,p)
        d=degree_lower(a)
        # Exact implications from Fulton (c=1 => degree 0) and the
        # coefficient-two theorem (c=2 => degree 1), plus saturation.
        lower.append((q,1+d,p))
    return min(4,sum(k for _,k,_ in lower)),lower

valid=[m for m in range(128) if cost(m)<=9]
ct=Counter(); bywall=Counter(); unresolved=Counter()
proof=hashlib.sha256(); first=None; residual=None
for l in valid:
    for m in valid:
        if l>m or cost(l)+cost(m)>13: continue
        for n in valid:
            if cost(l)+cost(m)+cost(n)>13: continue
            if not ((l|m)&1):
                ct["both first gaps zero: not tested"]+=1
                continue
            v=0; cert=None
            for a,b in ((l,m),(m,l)):
                if not b&1: continue
                u,c=classes(a,b,n)
                if u>v: v,cert=u,c
                if v>=4: break
            ct["at least four" if v==4 else "lower bound below four"]+=1
            bywall[(int(bool(l&1))+int(bool(m&1)),v)]+=1
            if v==4:
                proof.update(bytes((l,m,n)))
                if cert is not None and first is None: first=(l,m,n,cert)
            else:
                unresolved[(cost(l)+cost(m)+cost(n),v)]+=1
                if residual is None: residual=(l,m,n,cert)
print("Distinct elementary seed hives:",ns,"; rank-seven rows/inner vertices:",RI.shape)
print("Unordered input gap supports; output distinguished:",dict(ct))
print("By number of first gaps positive, truncated certified lower bound:",dict(sorted(bywall.items())))
print("Remaining by total wall cost and lower bound:",dict(sorted(unresolved.items())))
print("Nontrivial projection example (gap masks, then q/class lower bound/possible tight j-mask):",first)
print("First unexcluded support, not a witness:",residual)
print("Number of different seed sums tested:",degree_lower.cache_info().currsize,
      "covered-mask replay SHA256:",proof.hexdigest(),"seconds",round(time.monotonic()-start,1))
```
