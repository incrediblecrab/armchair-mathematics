```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Cadical195
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = monotonic()
N, n = 40, 18
V = list(range(N))
edges = list(combinations(V, 2))
E = [[0]*N for _ in V]
for t,(i,j) in enumerate(edges,1):
    E[i][j] = E[j][i] = t

# One occupied arc, with exactly 18 common vertices. In arc order the
# blue edges among them go from level S to a later level T. Both levels
# have size 9. There is a perfect matching: otherwise Konig gives an
# independent set of at least 10. In particular every prefix is ballot.
words = []
for ss in combinations(range(n),9):
    if all(x <= 2*i for i,x in enumerate(ss)):
        w = np.zeros(n, dtype=bool)
        w[list(ss)] = True
        words.append(w)
words = np.array(words)
assert len(words) == 4862
upper = np.triu(np.ones((n,n),dtype=bool),1)

def core(m,cut):
    # First cut vertices in cyclic arc order come LAST in linear order.
    order = np.r_[np.arange(cut,n),np.arange(cut)]
    b = m[:,order,None] & ~m[:,None,order] & (order[:,None]<order[None,:])
    return upper & ~(b | b.transpose(0,2,1))

def red_dp(red, gaps=()):
    # L/R: pinned first vertex, with the opposite end of the interval
    # free. EL/EH: both last vertices pinned, growing from the outside.
    B = len(red)
    base = np.broadcast_to(np.triu(np.ones((n,n),bool)), red.shape)
    L = R = base
    for k in range(2,11):
        a,b = np.zeros_like(red),np.zeros_like(red)
        a[:,:-1,:] = R[:,1:,:]
        b[:,:,1:] = L[:,:,:-1]
        L = np.logical_or.accumulate(red & a,axis=2)
        R = np.logical_or.accumulate((red & b)[:,::-1,:],axis=1)[:,::-1,:]
        if k == 9:
            L9,R9 = L,R
    fail = L.any(axis=(1,2)) | R.any(axis=(1,2))
    if not gaps:
        return fail,{}
    EL = EH = red
    for k in range(3,10):
        a,b = np.zeros_like(red),np.zeros_like(red)
        a[:,:,:-1] = np.logical_or.accumulate(EL[:,:,:0:-1],axis=2)[:,:,::-1]
        b[:,1:,:] = np.logical_or.accumulate(EH[:,:-1,:],axis=1)
        EL,EH = red & b,red & a
    forced = {}
    for g in gaps:
        f = np.zeros((B,n),bool)
        if g:
            f[:,:g] |= L9[:,:g,g-1]
        if g<n:
            f[:,g:] |= R9[:,g,g:]
        if 0<g<n:
            f[:,:g] |= EL[:,:g,g:].any(axis=2)
            f[:,g:] |= EH[:,:g,g:].any(axis=1)
        forced[g] = f
    return fail,forced

# Check all four leaf-extension cases against the defining path on
# sorted subsets, including insertion in the middle of a wrapped core.
def check_dp():
    rng = np.random.default_rng(470718)
    for rep in range(3):
        r = (rng.random((n,n))<.7) & upper
        bad,forced = red_dp(r[None],range(n+1))
        if bad[0]:
            r[10:,:] = False
            r[:,10:] = False
            bad,forced = red_dp(r[None],range(n+1))
        if bad[0]:
            continue
        for g in (0,4,9,14,18):
            order = list(range(g))+[-1]+list(range(g,n))
            needed = set()
            pat = (0,9,1,8,2,7,3,6,4,5)
            for s in combinations(range(n),9):
                t = [x for x in order if x==-1 or x in s]
                for flip in (False,True):
                    p = [t[9-i if flip else i] for i in pat]
                    if -1 not in (p[0],p[-1]):
                        continue
                    if p[-1]==-1:
                        p.reverse()
                    if all(r[min(x,y),max(x,y)] for x,y in zip(p[1:],p[2:])):
                        needed.add(p[1])
            assert needed == set(np.flatnonzero(forced[g][0]))
        return
    raise AssertionError("no nonviolating validation core")
check_dp()

# All 19 absolute-order cuts, without identifying rotations. Removing
# the anchors for this test loses no compulsory red edges on the core.
good = {}
for cut in range(19):
    ok = []
    for lo in range(0,len(words),256):
        r = core(words[lo:lo+256],cut)
        bad,_ = red_dp(r)
        ok.extend((lo+np.flatnonzero(~bad)).tolist())
    good[cut] = ok
print("c=18: numbers of maximal common cores free of red P10 by linear cut:",
      [len(good[c]) for c in range(19)], "of",len(words),"per cut",flush=True)

# Exact fixed-point pruning on every packed layout (the occupied arc
# has precisely 18 slots). If an exterior vertex could be appended or
# prepended to a forced red P9 by one red edge, that edge is blue.
# A pair with >=19 common blue neighbors cannot itself be blue.
# Iterate both implications, treating unforced core edges as free.
def screen(u,v,arc):
    common = sorted(arc)
    cut = sum(x>v for x in arc) if arc[0] != u+1 else 0
    assert list(arc[cut:]+arc[:cut]) == common
    outside = [x for x in V if x not in arc and x not in (u,v)]
    gs = Counter(sum(j<x for j in common) for x in outside)
    counts = Counter()
    survivors = []
    for lo in range(0,len(good[cut]),128):
        ids = np.array(good[cut][lo:lo+128],dtype=int)
        r = core(words[ids],cut)
        while len(ids):
            bad,fs = red_dp(r,gs)
            # Every common vertex also sees both anchors and at least
            # one matching partner in the common core.
            deg = np.full((len(ids),n),3,dtype=np.int16)
            shared = np.full((len(ids),n,n),2,dtype=np.int16)
            for g,m in gs.items():
                f = fs[g]
                deg += m*f
                shared += m*(f[:,:,None]&f[:,None,:])
            overflow = (deg>27).any(axis=1)
            counts["red"] += int(bad.sum())
            counts["degree"] += int((overflow & ~bad).sum())
            new = r | (upper & (shared>=19))
            active = (new!=r).any(axis=(1,2))
            keep = ~(bad|overflow)
            done = keep & ~active
            for z in np.flatnonzero(done):
                survivors.append((int(ids[z]),r[z].copy(),
                                  {g:f[z].copy() for g,f in fs.items()}))
            more = keep & active
            ids,r = ids[more],new[more]
    counts["survive"] = len(survivors)
    assert sum(counts.values())==len(good[cut])
    return cut,counts,survivors

layouts = []
for u,v in edges:
    if (u,v)>(39-v,39-u):
        continue
    A,D = V[u+1:v],V[v+1:]+V[:u]
    for arc in (A,D):
        if len(arc)==18:
            layouts.append((u,v,arc))
samples = []
for u,v,arc in layouts:
    cut,counts,sur = screen(u,v,arc)
    print("packed", (u,v), "counts", (18,0) if arc[0]==u+1 else (0,18),
          "cut",cut,"core survivors before/after propagation",len(good[cut]),
          dict(counts),flush=True)
    # Take the least ambiguous S/T word left in this branch for a
    # completely unrestricted completion query; no other edge is fixed
    # except by necessary implications of that word.
    if sur:
        t,r,f = min(sur,key=lambda e:(-int(e[1].sum()),e[0]))
        samples.append((u,v,arc,t,r,f))
print("packed branches fully excluded",len(layouts)-len(samples),
      "of",len(layouts),"elapsed",round(monotonic()-start,1),flush=True)

def certificate(B):
    @lru_cache(None)
    def paths(i,j,low,k):
        if k==0: return 1
        if j-i<=k: return 0
        if low:
            return sum(paths(i,h,False,k-1) for h in range(i+1,j) if not B[i,h])
        return sum(paths(h,j,True,k-1) for h in range(i+1,j) if not B[h,j])
    A = np.triu(B.astype(np.int64),1)
    return tuple(sum(paths(i,j,d,8) for i,j in edges if not B[i,j])
                 for d in (False,True))+(int(((A@A@A@A)*A).sum()),)

def query(sample,stop):
    u,v,arc,t,r,fs = sample
    C = sorted(arc)
    D = [x for x in V if x not in (u,v) and x not in C]
    # The unoccupied arc is oriented away from its starting anchor.
    if arc[0]==u+1:
        D = V[v+1:]+V[:u]; src,dst = v,u
    else:
        D = V[u+1:v]; src,dst = u,v
    s = Cadical195()
    pool = IDPool(start_from=781)
    add = s.add_clause
    def bound(xs,lo,hi):
        if lo:
            s.append_formula(CardEnc.atleast(xs,bound=lo,vpool=pool,
                                             encoding=EncType.seqcounter).clauses)
        if hi<len(xs):
            s.append_formula(CardEnc.atmost(xs,bound=hi,vpool=pool,
                                            encoding=EncType.seqcounter).clauses)
    add([E[u][v]])
    for i,x in enumerate(C):
        add([E[u][x]]); add([E[v][x]])
        for j in range(i+1,n):
            if r[i,j]:
                add([-E[x][C[j]]])
    for x in D:
        add([-E[u][x],-E[v][x]])
        for j in np.flatnonzero(fs[sum(y<x for y in C)]):
            add([E[x][C[j]]])
    for w in (u,v):
        bound([E[w][x] for x in D],6,8)
        # Its 18 common neighbors occupy two saturated path levels.
        # All exclusive neighbors therefore have the third level.
        for x,y in combinations(D,2):
            add([-E[w][x],-E[w][y],-E[x][y]])
    for x,y in combinations(D,2):
        add([-E[src][x],-E[x][y],-E[y][dst]])
    for w in V:
        bound([E[w][x] for x in V if x!=w],0,27)

    # Every perfect matching between the two common levels uses only
    # blue edges. Encoding existential matching does not complete them.
    incident = {x:[] for x in C}
    for i,x in enumerate(arc):
        if words[t,i]:
            for j in range(i+1,n):
                if not words[t,j]:
                    y=arc[j]
                    z=pool.id()
                    incident[x].append(z); incident[y].append(z)
                    add([-z,E[x][y]])
    for ls in incident.values():
        bound(ls,1,1)

    new = pool.id
    W = {(i,j):new() for i,j in edges if j-i>=2}
    for i,h,j in combinations(V,3):
        add([-E[i][h],-E[h][j],W[i,j]])
        if h-i>=2 and j-h>=2:
            add([-E[i][j],-W[i,h],-W[h,j]])
    L,R = {},{}
    for width in range(1,N):
        for i in range(N-width):
            j=i+width
            for d,opp,left in ((L,R,True),(R,L,False)):
                a=(i,j-1) if left else (i+1,j)
                b=(i+1,j) if left else (i,j-1)
                for k in range(2,min(10,width+1)+1):
                    tail=[] if k==10 else [new()]
                    if tail: d[i,j,k]=tail[0]
                    if (*a,k) in d: add([-d[*a,k],*tail])
                    if k==2: add([E[i][j],*tail])
                    elif (*b,k-1) in opp: add([E[i][j],-opp[*b,k-1],*tail])
    try:
        while monotonic()<stop:
            s.conf_budget(180)
            ans=s.solve_limited()
            if ans is None: continue
            if not ans: return "UNSAT"
            B=np.zeros((N,N),bool)
            for z in s.get_model():
                if 1<=z<=780:
                    i,j=edges[z-1]; B[i,j]=B[j,i]=True
            counts=certificate(B)
            assert counts==(0,0,0)
            print("WITNESS symmetric blue masks",
                  [sum(1<<j for j in V if B[i,j]) for i in V],
                  "counts",counts,flush=True)
            return "WITNESS"
        return "UNKNOWN"
    finally:
        s.delete()

for sample in samples:
    if monotonic()>start+260: break
    u,v,arc,t,_,_ = sample
    result=query(sample,min(start+267,monotonic()+7))
    print("completion",u,v,"arc-start",arc[0],"cyclic word",
          ''.join('S' if b else 'T' for b in words[t]),result,flush=True)
    if result=="WITNESS": break
```
