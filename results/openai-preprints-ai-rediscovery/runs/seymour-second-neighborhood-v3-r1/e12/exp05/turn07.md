```python
from itertools import combinations, product
from functools import reduce
from operator import or_
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm, prod
import numpy as np
from scipy.optimize import linprog

# Finish the fixed-degree box. Normalize the three star-edge translations
# by vertex gauges; refine surviving boxes by the three remaining phases.
I = range(4)
edges = list(combinations(I, 2))
degs = [(2,2),(2,2),(2,2),(1,1),(2,1),(1,1)]
pc = int.bit_count
def mask(xs):
    return reduce(or_, (1 << (x % 6) for x in xs), 0)
bits = [[t for t in range(6) if a >> t & 1] for a in range(64)]
rot = np.array([[mask(t+h for t in bits[a]) for h in range(6)] for a in range(64)], dtype=np.int16)
ss = np.array([[mask(t+h for t in bits[a] for h in bits[b]) for b in range(64)] for a in range(64)], dtype=np.int16)
pop = np.array([pc(a) for a in range(64)],dtype=np.int16)
can = rot.min(axis=1)
def domain(p,q):
    out = []
    for a,b in product(range(64),repeat=2):
        if pc(a)!=p or pc(b)!=q or a & mask(-t for t in bits[b]): continue
        orb = sorted({(int(rot[a,t]),int(rot[b,-t])) for t in range(6)})
        if orb[0] == (a,b): out.append((a,b,len(orb)))
    return np.array(out)
opts = [domain(*z) for z in degs]
mn = np.zeros((64,64,64),dtype=np.int16)
for a,b,c in product(sorted(set(map(int,can))),repeat=3):
    mn[a,b,c] = pop[a | rot[b,:,None] | rot[c,None,:]].min()

def rational(v):
    u = [Fraction(float(t)).limit_denominator(1000000) for t in v]
    den = lcm(*(x.denominator for x in u))
    v = [int(x*den) for x in u]
    assert min(v)>=0 and 64*sum(v)+den<2**62
    return np.array(v,dtype=np.int64),den

# Classify strict 4-row systems in batches. A floating LP only suggests a
# rational vector; every hit below is classified by an integer inequality.
batchcache = []
def strict_batch(H):
    idx = np.arange(len(H))
    good = []
    def use(ok,v,idx):
        if ok:
            hit = ((H[idx] @ v)>0).all(axis=1)
            good.append(idx[hit])
        else:
            hit = ((v @ H[idx])<=0).all(axis=1)
        return idx[~hit]
    for ok,v in batchcache:
        if not len(idx): break
        idx = use(ok,v,idx)
    while len(idx):
        M = H[idx[0]].astype(np.int64)
        r = linprog(np.ones(4),A_ub=-M,b_ub=-np.ones(4),bounds=(1,None),method="highs")
        if r.success:
            v,_ = rational(r.x)
            assert min(v)>0 and min(M@v)>0
            ok = True
        else:
            assert r.status==2
            y = linprog(np.ones(4),A_ub=np.vstack((M.T,-np.ones(4))),b_ub=[0]*4+[-1],
                        bounds=(0,None),method="highs")
            assert y.success
            v,_ = rational(y.x)
            assert v.max()>0 and max(v@M)<=0
            ok = False
        batchcache.append((ok,v))
        nxt = use(ok,v,idx)
        assert len(nxt)<len(idx)
        idx = nxt
    return np.concatenate(good) if good else np.empty(0,dtype=int)

# Mv >= rhs, v >= 0. Keep exact witnesses and exact Farkas proofs.
pcache = defaultdict(list)
def probe(M,rhs):
    M = np.asarray(M,dtype=np.int64)
    rhs = np.asarray(rhs,dtype=np.int64)
    key = tuple(rhs)
    for ok,v,d in pcache[key]:
        if ok:
            if np.all(M@v >= d*rhs): return True,v,d
        elif np.all(v@M<=0):
            return False,v,d
    r = linprog(np.ones(4),A_ub=-M,b_ub=-rhs,bounds=(0,None),method="highs")
    if r.success:
        v,d = rational(r.x)
        assert np.all(M@v >= d*rhs)
        pf = True,v,d
    else:
        assert r.status==2
        y = linprog(np.ones(len(M)),A_ub=np.vstack((M.T,-rhs)),
                    b_ub=[0]*4+[-1],bounds=(0,None),method="highs")
        assert y.success
        v,d = rational(y.x)
        assert max(v@M)<=0 and v@rhs>0
        pf = False,v,d
    pcache[key].append(pf)
    return pf

def reachable(A,i):
    a = A[:,i,:].copy()
    for k in I:
        a |= ss[A[:,i,k,None], A[:,k,:]]
    return a

tree = Counter()
root_counts = Counter()
uncond = Counter()
grand = Counter()
printed = set()
eye = np.eye(4,dtype=np.int64)
def finish(rep,lens):
    # For each possible value of a star edge, choose one translation taking
    # it to the representative. This gives a bijection on all leaf choices.
    # Thus every normalized leaf tuple has exactly prod(lens[:3]) preimages.
    choices = []
    for i,j in edges[3:]:
        a,b = int(rep[i,j]),int(rep[j,i])
        seen = {}
        for t in range(6):
            seen.setdefault((int(rot[a,t]),int(rot[b,-t])),t)
        choices.append(list(seen.values()))
    phases = np.array(list(product(*choices)),dtype=int)
    n = len(phases)
    mult = prod(map(int,lens[:3]))
    assert n*mult==prod(map(int,lens))
    A = np.repeat(rep[None,:,:],n,axis=0)
    shifts = np.zeros_like(A)
    for e,(i,d) in enumerate(edges[3:]):
        t = phases[:,e]
        shifts[:,i,d],shifts[:,d,i] = t,-t
        A[:,i,d] = rot[rep[i,d],t]
        A[:,d,i] = rot[rep[d,i],-t]
    R = np.stack([reachable(A,i) for i in I],axis=1)
    Q = 2*pop[A]-pop[R]
    good = strict_batch(Q)
    grand["exact strict assignments"] += len(good)*mult
    if len(good) and "strict" not in printed:
        z = good[0]
        v = next(v for ok,v in batchcache if ok and np.all(Q[z]@v>0))
        print("ACTUAL STRICT TEMPLATE",A[z].tolist(),v.tolist(),(Q[z]@v).tolist(),flush=True)
        printed.add("strict")

    costs=[]; tails=[]; single=[]
    for i,d in product(I,repeat=2):
        if i==d: continue
        a = int(rep[i,d])
        for h in range(1,1<<pc(a)):
            D = mask(t for k,t in enumerate(bits[a]) if h>>k&1)
            rem = A[:,i,d] ^ rot[D,shifts[:,i,d]%6]
            Ac = A.copy()
            Ac[:,i,d] = rem
            Rc = reachable(Ac,i)
            assert np.all((Rc & ~R[:,i,:])==0)
            C = -pop[R[:,i,:] & ~Rc]
            C[:,d] += 2*pc(D)
            if pc(D)==1: single.append(len(tails))
            costs.append(C); tails.append(i)
    tails = np.array(tails)
    C = np.stack(costs,axis=1)
    allids = list(range(len(tails)))
    # If cutting fails even at the original strict weights, then
    # (C_mask - Q_tail)x >= 0: every non-tail row could only improve.
    # Maximize the DIFFERENCE per entry to keep endpoint-loss correlations.
    diff = C-Q[:,tails,:]

    def classify(idx):
        hi,lo = Q[idx].max(axis=0),Q[idx].min(axis=0)
        if not len(strict_batch(hi[None,:,:])): return "upper",None
        cu,du = C[idx].max(axis=0),diff[idx].max(axis=0)
        for tag,ids in [("single-weight",single),("joint-weight",allids)]:
            M = np.vstack((eye,hi,du[ids]))
            rhs = [1]*8+[0]*len(ids)
            ok,v,d = probe(M,rhs)
            if not ok: return tag,(M,rhs,v)
        for tag,ids in [("inverse",[]),("single-price",single),("joint-price",allids)]:
            M = np.vstack((hi,-lo,cu[ids]))
            for k in I:
                unit = [int(i==k) for i in I]
                rhs = unit+[-u for u in unit]+[int(tails[e]==k) for e in ids]
                ok,v,d = probe(M,rhs)
                if not ok: return tag,(M,rhs,v)
        return None,None

    def visit(idx,depth):
        tag,pf = classify(idx)
        if depth==0: root_counts[tag or "split"] += 1
        if tag or depth==3:
            label = (depth,tag or "survives")
            tree[label] += len(idx)*mult
            if tag=="joint-price" and tag not in printed:
                M,rhs,v = pf
                print("joint price essential at this node",rep.tolist(),"fixed phases",phases[idx[0],:depth].tolist(),
                      "Farkas rows",[(int(t),M[h].tolist(),rhs[h]) for h,t in enumerate(v) if t],
                      "combination",(v@M).tolist(),int(v@rhs),flush=True)
                printed.add(tag)
            return
        for t in np.unique(phases[idx,depth]):
            visit(idx[phases[idx,depth]==t],depth+1)

    # Independent unconditional audit: no minimal-offset hypothesis, using
    # only entrywise upper matrices at gauge-refined nodes.
    def audit(idx,depth):
        if not len(strict_batch(Q[idx].max(axis=0)[None,:,:])):
            uncond[depth] += mult*len(idx)
        elif depth<3:
            for t in np.unique(phases[idx,depth]):
                audit(idx[phases[idx,depth]==t],depth+1)
        else:
            uncond["strict"] += mult*len(idx)
    allidx = np.arange(n)
    audit(allidx,0)
    visit(allidx,0)

rest = np.array(list(product(*(range(len(o)) for o in opts[1:]))),int)
for h0 in range(len(opts[0])):
    T = np.column_stack((np.full(len(rest),h0),rest))
    n = len(T)
    A = np.zeros((n,4,4),dtype=np.int16); lens = np.zeros_like(T)
    for e,(i,j) in enumerate(edges):
        tmp = opts[e][T[:,e]]
        A[:,i,j],A[:,j,i],lens[:,e] = tmp.T
    weights = lens.prod(axis=1)
    hi = np.zeros_like(A)
    for i in I:
        hi[:,i,i] = -pop[reduce(or_,[ss[A[:,i,k],A[:,k,i]] for k in I])]
        for j in I:
            if i==j: continue
            k,t = [l for l in I if l not in (i,j)]
            at = (can[A[:,i,j]],can[ss[A[:,i,k],A[:,k,j]]],can[ss[A[:,i,t],A[:,t,j]]])
            hi[:,i,j] = 2*pop[A[:,i,j]]-mn[at]
    keep = strict_batch(hi)
    grand["shapes"] += n
    grand["assignments"] += int(weights.sum())
    grand["loose upper survivors (shapes)"] += len(keep)
    grand["loose upper survivors (assignments)"] += int(weights[keep].sum())
    for z in keep: finish(A[z],lens[z])
    if len(keep): print("through first shape",h0,dict(grand),flush=True)
assert sum(tree.values())==sum(uncond.values())==grand["loose upper survivors (assignments)"]
assert uncond["strict"]==grand["exact strict assignments"]
print("totals",dict(grand))
print("root box counts",dict(root_counts))
print("weighted terminal counts by depth/test",dict(tree))
print("unconditional weighted terminal counts by phase depth",dict(uncond))
```
