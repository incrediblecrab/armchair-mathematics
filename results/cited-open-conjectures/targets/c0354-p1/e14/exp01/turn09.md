```python
from math import comb
from time import monotonic
from functools import lru_cache
from collections import Counter
import numpy as np
import networkx as nx
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

start = monotonic()
d = 17
S = np.arange(1 << d, dtype=np.int32)
J = np.arange(d+1, dtype=np.int8)
P = np.zeros((len(S),d+1),dtype=np.int8)
for j in range(d):
    P[:,j+1] = P[:,j] + ((S >> j) & 1)
rank = P[:,-1].copy()
peak = (2*P-J).max(axis=1)
def members(a,b):
    return S[peak >= np.maximum(2*a,2*rank+2*b-d)]
def meet(xs,a,b,ys,c,e):
    need = np.maximum(a+c,rank[xs,None]+rank[ys]+b+e-d)
    ok = np.zeros(need.shape,dtype=bool)
    for j in range(a+c,d-b-e+1):
        ok |= P[xs,j,None]+P[ys,j]-j >= need
    return ok
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z
def rc(x):
    return int(format(((1<<d)-1)^int(x),"017b")[::-1],2)
def left(r):
    return [(1<<min(k,r-1))-1 | (((1<<max(0,k-r+1))-1)<<(2*r))
            for k in range(d-r)]
def probes(r):
    return sorted(set(left(r)) | {rc(z) for z in left(8-r)})
def inside(x,a,b,r):
    return (P[x,2*r] >= a+r) & (rank[x]-P[x,2*r+1] <= 8-r-b)

# A winner needs an outsider to EVERY radius, not only radius four.
# For 1<=r<=7, a left-deficit outsider in layer (a,b) can lose up to a
# early ones and move to (0,0): the prefix threshold drops by a and the
# rank threshold drops by the number deleted plus b. Packing leftmost
# subject to <=r-1 early ones can only help. Reflect for a right excess.
# All the resulting 00 probes pass one another, so the joint extension
# condition for a named-layer clique is exact, with no anchor-pair relaxation.
radii = (4,3,5,2,6,1,7)
for r in radii:
    zz = np.array(probes(r))
    assert not inside(zz,0,0,r).any()
allz = np.array(sorted({z for r in radii for z in probes(r)}))
assert meet(allz,0,0,allz,0,0).all()

def projected(keys,seconds):
    deadline = min(monotonic()+seconds,start+157)
    def clock():
        if monotonic()>deadline:
            raise TimeoutError
    V = [members(*k) for k in keys]
    off = np.cumsum([0]+[len(v) for v in V]).tolist()
    blocks = [((1<<len(v))-1)<<off[i] for i,v in enumerate(V)]
    U = (1<<off[-1])-1
    adj = []
    for (a,b),xs in zip(keys,V):
        for j in range(0,len(xs),128):
            adj.extend(pack(row) for row in np.concatenate(
                [meet(xs[j:j+128],a,b,v,*k) for v,k in zip(V,keys)],axis=1))
    assert all((m>>i)&1 for i,m in enumerate(adj))
    def groups(rows):
        C = {}
        for i,m in enumerate(rows):
            C[m] = C.get(m,0)|(1<<i)
        return list(C.items())
    atoms = sorted(groups(adj),key=lambda p:-p[1].bit_count())
    nb,vs = zip(*atoms)
    rep = [(g&-g).bit_length()-1 for g in vs]
    an = [sum(1<<j for j,t in enumerate(rep) if (m>>t)&1) for m in nb]
    single = []
    for i,bl in enumerate(blocks):
        tt = groups([(adj[j]&bl)>>off[i] for j in range(off[i],off[i+1])])
        G = nx.Graph()
        G.add_nodes_from(range(len(tt)))
        for j,(m,v) in enumerate(tt):
            for k,(n,q) in enumerate(tt[:j]):
                if m&q:
                    G.add_edge(j,k)
        single.append([sum(tt[j][1] for j in cl)<<off[i] for cl in nx.find_cliques(G)])
    zpool = {z:pack(np.concatenate(
        [meet(np.array([z]),0,0,v,*k)[0] for v,k in zip(V,keys)])) for z in allz}
    def maximal(ms):
        ans = []
        for m in sorted(set(ms),key=int.bit_count,reverse=True):
            if not any((m&n)==m for n in ans):
                ans.append(m)
        return ans
    roots = [U]
    nroots = []
    for r in radii:
        clock()
        rr = maximal(zpool[z] for z in probes(r))
        roots = maximal(m&n for m in roots for n in rr)
        nroots.append(len(roots))
    print("joint outsider pools after each radius",keys,nroots,flush=True)
    F = {}
    def counts(m):
        return tuple((m&b).bit_count() for b in blocks)
    def dominated(x):
        return any(all(a<=b for a,b in zip(x,y)) for y in F)
    def put(ch):
        x = counts(ch)
        if not dominated(x):
            for y in list(F):
                if all(a<=b for a,b in zip(y,x)):
                    del F[y]
            F[x] = ch
    for r in range(9):
        pp = pack(np.concatenate([inside(v,*k,r) for v,k in zip(V,keys)]))
        for root in roots:
            put(root&pp)
    @lru_cache(maxsize=24000)
    def ub(i,p):
        return max((p&q).bit_count() for q in single[i]) if p else 0
    nodes = 0
    def visit(am,raw,ch):
        nonlocal nodes
        nodes += 1
        if nodes%128==0:
            clock()
        x = counts(ch)
        if not am:
            put(ch)
            return
        if dominated(tuple(x[i]+ub(i,raw&b) for i,b in enumerate(blocks))):
            return
        forced = 0
        pivot = None
        small = len(atoms)+1
        for i in bits(am):
            bad = am&~an[i]
            if not bad:
                forced |= 1<<i
            elif (n:=bad.bit_count())<small:
                small,pivot = n,i
        if forced:
            take = raw&sum(vs[i] for i in bits(forced))
            visit(am^forced,raw^take,ch|take)
            return
        branch = (am&~an[pivot])|(1<<pivot)
        while branch:
            b = branch&-branch
            i = b.bit_length()-1
            branch ^= b
            take = raw&vs[i]
            am ^= b
            raw ^= take
            visit(am&an[i],raw&nb[i],ch|take)
    try:
        for root in roots:
            visit(sum(1<<i for i,g in enumerate(vs) if root&g),root,0)
    except TimeoutError:
        print("TIME LIMIT: unfinished frontier discarded",keys,nodes,flush=True)
        return None
    for x,ch in F.items():
        assert counts(ch)==x and all((adj[i]&ch)==ch for i in bits(ch))
        assert all(any((ch&~zpool[z])==0 for z in probes(r)) for r in radii)
    ff = np.array(sorted(F),dtype=np.int64)
    print("exact joint frontier; raw, classes, nodes, profiles, max coordinate sum:",
          keys,off[-1],len(atoms),nodes,len(ff),int(ff.sum(axis=1).max()),flush=True)
    if len(ff)<=36:
        print("profiles",ff.tolist(),flush=True)
    return keys,ff

five = [(2,4),(3,3),(4,2),(3,4),(4,3)]
old5 = np.array([[0,0,158,0,0],[0,112,154,0,22],[46,126,109,10,18],
                 [63,147,71,13,15],[71,147,63,15,13],[109,126,46,18,10],
                 [154,112,0,22,0],[158,0,0,0,0]])
fronts = []
for keys,sec in [(five,30),([(a,7-a) for a in range(8)],30),
                 ([(a,6-a) for a in range(1,6)],40),
                 ([(a,6-a) for a in range(7)],50)]:
    if monotonic()>start+150:
        break
    try:
        res = projected(keys,sec)
    except TimeoutError:
        print("TIME LIMIT: incomplete preprocessing, not used",keys,flush=True)
        continue
    if res is not None:
        fronts.append(res)
        if keys==five:
            F = res[1]
            assert all(np.any(np.all(old5>=x,axis=1)) for x in F)
            print("old five-layer maximal profiles now impossible:",
                  [x.tolist() for x in old5 if not np.any(np.all(F>=x,axis=1))],flush=True)

@lru_cache(None)
def L(m,r):
    return sum(comb(m,i) for i in range(r+1))
def K(m,t):
    if not t:
        return 1<<m
    r,e = divmod(m-t,2)
    return (1<<e)*L(t+2*r,r)
@lru_cache(None)
def product(n,p,q):
    if min(p,q)==0:
        return K(n,max(p,q))
    s,e = divmod(n-p-q,2)
    return (1<<e)*max(L(p+2*r,r)*L(q+2*s-2*r,s-r) for r in range(s+1))
def bc(n,k):
    return comb(n,k) if 0<=k<=n else 0

# Universal slice rows. The auxiliary outer-block lengths R,T need NOT
# equal, or be smaller than, the target block lengths: realize the same
# named traces on fresh blocks. A trace from (a,b) uses a-u omissions
# and b-v inclusions. The prefix test gives intersection R+2u and common
# omissions T+2v on d+R+T coordinates. Missing original layers get zero.
keys = [(a,b) for a in range(8) for b in range(8-a)]
ix = {k:i for i,k in enumerate(keys)}
H = [product(d,2*a,2*b) for a,b in keys]
H[ix[3,3]] = 147
lens = list(range(11))+[12,14,16,18,20,23,25,30,36,42,47,48,60,84]
rows,rr = [],[]
seen = set()
def add(row,rhs):
    t = tuple(row)
    if sum(c*h for c,h in zip(t,H))>rhs and (t,rhs) not in seen:
        seen.add((t,rhs))
        rows.append(t)
        rr.append(rhs)
for u,v in keys:
    for r in lens:
        for s in lens:
            n,t,h = d+r+s,r+2*u,s+2*v
            if u+v or min(t,h)<=1:
                rhs = product(n,t,h)
            elif max(t,h)>=48 or tuple(sorted((t,h))) in ((16,20),(20,25)):
                # Reported slack-17 results; explicitly conditional in the output.
                rhs = product(n,t,h)
            else:
                rhs = K(n,t)*K(n,h)//(1<<n)
            add([bc(r,a-u)*bc(s,b-v) for a,b in keys],rhs)
for u,v,rhs in [(1,1,1284),(5,4,5787),(4,3,4503),(3,2,3219),(2,1,1935)]:
    for c,e in [(u,v),(v,u)]:
        add([c if k==(2,3) else e if k==(3,2) else 0 for k in keys],rhs)
raw = np.array(rows,dtype=np.int64)
rhsarr = np.array(rr,dtype=np.float64)
hn = np.array(H,dtype=float)
norm = raw.astype(float)*hn/rhsarr[:,None]
print("universal translated slice / joint rows retained:",len(rows),flush=True)

def setup(use):
    m = len(keys)
    sz = m+sum(len(F) for _,F in use)
    offsets = []
    fr,eq = [],[]
    off = m
    for kk,F in use:
        offsets.append((off,len(F)))
        e = np.zeros(sz)
        e[off:off+len(F)] = 1
        eq.append(e)
        for t,k in enumerate(kk):
            r = np.zeros(sz)
            r[ix[k]] = 1
            r[off:off+len(F)] = -F[:,t]/H[ix[k]]
            fr.append((r,ix[k],off,F[:,t].tolist()))
        off += len(F)
    return sz,offsets,fr,np.array(eq) if eq else None

models = [setup([(five,old5)]),setup(fronts if fronts else [(five,old5)])]
warm = [set(),set()]
def certified(p,q,model,hi=None):
    sz,offsets,fr,eq = models[model]
    m = len(keys)
    ww = [bc(p,a)*bc(q,b) for a,b in keys]
    B = product(p+q+d,p,q)
    hi = list(H) if hi is None else list(hi)
    obj = np.r_[-np.array(ww)*hn/B,np.zeros(sz-m)]
    # Only included rows enter the certificate. Stopping separation early
    # weakens the bound but cannot invalidate it.
    work = set(warm[model])
    for step in range(9):
        sel = sorted(work)
        Ar = np.zeros((len(sel)+len(fr),sz))
        if sel:
            Ar[:len(sel),:m] = norm[sel]
        if fr:
            Ar[len(sel):] = [r[0] for r in fr]
        res = linprog(obj,A_ub=Ar if len(Ar) else None,
                      b_ub=np.r_[np.ones(len(sel)),np.zeros(len(fr))] if len(Ar) else None,
                      A_eq=eq,b_eq=np.ones(len(offsets)) if offsets else None,
                      bounds=[(0,h/g) for h,g in zip(hi,H)]+[(0,1)]*(sz-m),method="highs")
        if not res.success:
            raise RuntimeError(res.message)
        over = np.einsum("ij,j->i",norm,res.x[:m],optimize=False)-1
        worst = np.flatnonzero(over>1e-8)
        if not len(worst) or step==8:
            break
        work.update(worst[np.argsort(over[worst])[-18:]].tolist())
    y = -res.ineqlin.marginals
    warm[model] = {i for j,i in enumerate(sel) if y[j]>1e-9}
    scale = 1<<55
    residual = [scale*v for v in ww]+[0]*(sz-m)
    bd = 0
    for i,f in zip(sel,y):
        mult = max(0,round(float(f)*B/rr[i]*scale))
        if mult:
            bd += mult*rr[i]
            for j,c in enumerate(rows[i]):
                residual[j] -= mult*c
    for (_,j,off,col),f in zip(fr,y[len(sel):]):
        mult = max(0,round(float(f)*B/H[j]*scale))
        residual[j] -= mult
        for l,c in enumerate(col):
            residual[off+l] += mult*c
    bd += sum(max(0,v)*h for v,h in zip(residual,hi))
    bd += sum(max(residual[o:o+n]) for o,n in offsets)
    return bd//scale,B

# First compare at the target, including an exact disjunction over the
# five-layer profiles rather than replacing that disjunction by its hull.
hi = H.copy()
hi[ix[2,2]],hi[ix[3,3]] = 2599,146
def branch_caps(row):
    h = hi.copy()
    for k,v in zip(five,row):
        h[ix[k]] = min(h[ix[k]],int(v))
    # Turn 7's two unconditional joint conflicts and their reflections.
    return h
F5 = next((f for k,f in fronts if k==five),old5)
old,B = certified(4,4,0,hi)
new,_ = certified(4,4,1,hi)
split = [certified(4,4,1,branch_caps(row))[0] for row in F5]
print("target conditional exact upper bounds old hull/new hull/new disjunction; B:",
      old,new,max(split),B,"five-layer branches killed outright",sum(x<=B for x in split),len(split),flush=True)

# Generate integer winners inside the OLD five-layer disjunction, and
# verify against every universal slice using exact Python integer arithmetic.
loc = [i for i,(a,b) in enumerate(keys) if a<=4 and b<=4]
WW = np.array([bc(4,keys[i][0])*bc(4,keys[i][1]) for i in loc])
rng = np.random.default_rng(907)
candidates = set()
rejected = []
for row in old5:
    if monotonic()>start+225:
        break
    upper = np.array(branch_caps(row))[loc]
    for _ in range(2):
        select = set(warm[1])
        for attempt in range(8):
            ind = sorted(select)
            obj = rng.normal(size=len(loc)) if attempt==0 else obj
            con = [LinearConstraint(WW,B+1,B+36)]
            if ind:
                con.append(LinearConstraint(raw[np.ix_(ind,loc)]/rhsarr[ind,None],-np.inf,1))
            res = milp(obj,integrality=np.ones(len(loc)),bounds=Bounds(np.zeros(len(loc)),upper),
                       constraints=con,options={"time_limit":0.8})
            if res.x is None:
                break
            v = np.rint(res.x).astype(np.int64)
            if np.any(v<0) or np.any(v>upper) or not B<int(WW@v)<=B+36:
                break
            full = [0]*len(keys)
            for i,n in zip(loc,v):
                full[i] = int(n)
            # Counts can be large in auxiliary blocks; avoid int64 dot overflow.
            candidate_viol = np.flatnonzero(np.einsum("ij,j->i",norm,np.array(full)/hn)>1-1e-9)
            bad = [int(i) for i in candidate_viol if sum(c*n for c,n in zip(rows[i],full))>rr[i]]
            if bad:
                select.update(bad[:30])
                continue
            assert all(sum(c*n for c,n in zip(r,full))<=cap for r,cap in zip(rows,rr))
            x = tuple(full)
            if x not in candidates:
                candidates.add(x)
                for kk,F in fronts:
                    core = {j:x[ix[k]] for j,k in enumerate(kk) if x[ix[k]]}
                    def impossible(c):
                        return not any(all(t[j]>=v for j,v in c.items()) for t in F)
                    if impossible(core):
                        for j in list(core):
                            sub = {l:t for l,t in core.items() if l!=j}
                            if impossible(sub):
                                core = sub
                        for j in core:
                            lo,up = 1,core[j]
                            while lo<up:
                                mid = (lo+up)//2
                                if impossible({**core,j:mid}):
                                    up = mid
                                else:
                                    lo = mid+1
                            core[j] = lo
                        rejected.append((int(WW@v),[(kk[j],n) for j,n in core.items()]))
                        break
            break
print("integer candidates checked / rejected by new joint frontiers:",
      len(candidates),len(rejected),"examples",rejected[:8],flush=True)

# Transfer over the full handoff parameter box, testing the large pairs
# first. No historical residual list is assumed; report only this sweep.
tested = prior = now = 0
fresh = []
unresolved = []
pts = sorted(((p,q) for q in range(2,48) for p in range(2,q+1)),
             key=lambda t:(-t[1],-t[0]))
for p,q in pts:
    if monotonic()>start+280:
        break
    b0,B = certified(p,q,0)
    b1,_ = certified(p,q,1)
    tested += 1
    prior += b0<=B
    now += b1<=B
    if b0>B>=b1:
        fresh.append((p,q,b0,b1,B))
    if b1>B:
        unresolved.append((p,q))
print("transfer conditional on reported smaller-slack and large-q optima: tested /",
      "old-five master cleared / new master cleared:",tested,prior,now,
      "new exclusions vs old-five master",len(fresh),"examples",fresh[:10],
      "unresolved",len(unresolved),"sweep complete",tested==len(pts),flush=True)
```
