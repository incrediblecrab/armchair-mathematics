```python
from functools import cache
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, hstack

tic = monotonic()
n = 13
ch = [(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,n-1)]
cb = {p:1<<k for k,p in enumerate(ch)}
@cache
def tri(i,j):
    if j-i<=1:
        return (0,)
    return tuple(a|b|cb.get((i,k),0)|cb.get((k,j),0)
                 for k in range(i+1,j) for a in tri(i,k) for b in tri(k,j))
T = tri(0,12)
assert len(T)==len(set(T))==58786 and all(t.bit_count()==10 for t in T)
ear = [cb[tuple(sorted(((i-1)%n,(i+1)%n)))] for i in range(n)]
q = ear[1]
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def bits(x):
    while x:
        b = x&-x
        yield b.bit_length()-1
        x ^= b

def model(separation):
    # Insert 2 and 3 vertices after old vertices 0 and separation, respectively.
    old,ga,gb = [],[],[]
    k = 0
    for j in range(8):
        old.append(k)
        k += 1
        if j==0:
            ga = [k,k+1]
            k += 2
        if j==separation:
            gb = [k,k+1,k+2]
            k += 3
    assert k==13
    bridges = [(ga[0],gb[0]),(ga[-1],gb[-1])]
    D = sum(b for p,b in cb.items() if set(p)<=set(old) or p in bridges)
    groups = {}
    Q = []
    for t in T:
        if t&q:
            Q.append(t)
        else:
            groups.setdefault(t&D,[]).append(t)
    keys = sorted(groups)
    layout = [t for e in keys for t in groups[e]]+Q
    M = len(T)-len(Q)
    starts = np.cumsum([0]+[len(groups[e]) for e in keys[:-1]])
    inc = [pack(np.fromiter((bool(t&(1<<i)) for t in layout),np.uint8,len(T)))
           for i in range(len(ch))]
    def meets(t):
        a = 0
        for i in bits(t):
            a |= inc[i]
        return a
    full = (1<<len(T))-1
    common = []
    for e in keys:
        a = full
        for t in groups[e]:
            a &= meets(t)
        common.append(np.unpackbits(
            np.frombuffer(a.to_bytes((len(T)+7)//8,"little"),np.uint8),
            bitorder="little",count=len(T)))
    A = np.stack(common)
    del common
    O = np.minimum.reduceat(A[:,:M],starts,axis=1).astype(bool)
    good = O.diagonal().copy()
    assert np.array_equal(O,O.T)
    S = A[good,M:].astype(bool)
    O = O[np.ix_(good,good)]
    del A
    B = [groups[e] for e,g in zip(keys,good) if g]
    ids = [e for e,g in zip(keys,good) if g]
    w = np.array(list(map(len,B)),dtype=np.int64)
    _,rep,h = np.unique(np.packbits(S.T,axis=1,bitorder="little"),axis=0,
                        return_index=True,return_counts=True)
    P = S[:,rep].T
    G = ~np.block([[O,P.T],[P,np.ones((len(h),len(h)),bool)]])
    wt = np.r_[w,h].astype(np.int64)
    assert np.array_equal(G,G.T) and not G.diagonal().any()
    print("old",old,"bridges",bridges,"Q=(0,2); bundles total/admissible",
          len(keys),len(B),"admissible outsider weight",int(w.sum()),
          "Q profiles",len(h),flush=True)
    # Mandatory tight sets for an efficient clique cover: recover them using
    # actual individual star completion, not the recorded trace.
    tight = []
    core = []
    for bundle in B:
        c = bundle[0]
        for t in bundle[1:]:
            c &= t
        core.append(c)
    for i,b in enumerate(ear):
        sel = np.array([bool(c&b) for c in core])
        keep = P[:,sel].all(axis=1)
        assert not sel.any() or O[np.ix_(sel,sel)].all()
        x = int(w[sel].sum())
        kept = int(h[keep].sum())
        if x+kept>16796:
            print("HIT: separation, ear center, selected trace IDs, outsiders, |N|, size",
                  separation,i,[j for j,s in zip(ids,sel) if s],x,16796-kept,x+kept,flush=True)
        if x+kept==16796:
            tight.append((i,np.r_[sel,keep]))
    print("ear seeds attaining 16796",[i for i,_ in tight],
          "best singleton",max(16796 if not len(w) else 0,
                               int((w+P.T@h).max())),flush=True)
    return G,wt,len(B),tight

def solve(sep,end):
    G,wt,a,tight = model(sep)
    v = len(wt)
    rng = np.random.default_rng(2600+sep)
    qs = np.arange(v)>=a
    labels = [row for i,row in tight if i!=1]
    cols = set()
    def generate(y,rounds):
        out = set()
        for r in range(rounds):
            # One random priority order, reused for all anchored cliques in this pass.
            pr = (0.03+np.maximum(0,y))*rng.exponential(1,v)
            p = np.argsort(-pr)
            g = [int.from_bytes(b.tobytes(),"little") for b in
                 np.packbits(G[np.ix_(p,p)],axis=1,bitorder="little")]
            L = [pack(row[p]) for row in labels]
            qbits = pack(qs[p])
            order = rng.permutation(len(L))
            for j in range(v):
                s = [int(p[j])]
                cand = g[j]
                if not qs[p[j]]:
                    opt = cand&qbits
                    if not opt:
                        out.add(tuple(s))
                        continue
                    u = (opt&-opt).bit_length()-1
                    s.append(int(p[u]))
                    cand &= g[u]
                for k in order:
                    opt = cand&L[k]
                    if opt:
                        u = (opt&-opt).bit_length()-1
                        s.append(int(p[u]))
                        cand &= g[u]
                while cand:
                    u = (cand&-cand).bit_length()-1
                    s.append(int(p[u]))
                    cand &= g[u]
                out.add(tuple(sorted(s)))
        return out
    cols.update(generate(np.sqrt(wt),7))
    print("initial conflict cliques",len(cols),flush=True)
    best = int(wt.sum())
    for it in range(80):
        if monotonic()>end-4:
            break
        C = sorted(cols)
        lens = np.fromiter(map(len,C),np.int32,len(C))
        ii = np.fromiter((u for row in C for u in row),np.int32,int(lens.sum()))
        jj = np.repeat(np.arange(len(C),dtype=np.int32),lens)
        A = coo_matrix((np.ones(len(ii)),(ii,jj)),shape=(v,len(C))).tocsc()
        B = hstack([A,eye(v,format="csc")],format="csc")
        sol = linprog(np.ones(B.shape[1]),A_ub=-B,b_ub=-wt,bounds=(0,None),
                      method="highs-ipm",options={"time_limit":max(1,end-monotonic()-2)})
        if not sol.success:
            print("LP stopped",sol.message,flush=True)
            break
        den = 1<<25
        cf = np.ceil(np.maximum(0,sol.x[:len(C)])*den).astype(np.int64)
        hit = np.zeros(v,dtype=np.int64)
        np.add.at(hit,ii,cf[jj])
        deficit = np.maximum(0,den*wt-hit)
        for k in np.flatnonzero(cf):
            u = C[k]
            assert G[np.ix_(u,u)].sum()==len(u)*(len(u)-1)
        assert np.all(hit+deficit>=den*wt)
        cost = int(cf.sum()+deficit.sum())
        best = min(best,cost//den)
        print("separation",sep,"iteration",it,"columns",len(C),"integer upper",
              cost//den,"best",best,"elapsed",round(monotonic()-tic,1),flush=True)
        if best<=16796:
            assert best==16796
            print("EXACT OPTIMUM",sep,best,"cover",cost,"/",den,
                  "nonzero cliques",np.count_nonzero(cf),flush=True)
            return True
        y = -sol.ineqlin.marginals
        new = generate(y,6 if it<10 else 12)-cols
        scored = [(sum(y[u] for u in c),c) for c in new]
        scored = [(s,c) for s,c in scored if s>1+1e-8]
        if not scored:
            print("pricing heuristic stalled; not an optimality certificate",flush=True)
            break
        scored.sort(reverse=True)
        sample = rng.choice(len(scored),min(500,len(scored)),replace=False)
        if len(cols)>max(6500,6*v):
            cols = {C[i] for i in np.flatnonzero(cf)}
        cols.update(c for _,c in scored[:min(900,v)])
        cols.update(scored[j][1] for j in sample)
    print("unresolved separation",sep,"exact upper",best,flush=True)
    return False

for sep in (4,3,2,1):
    if monotonic()-tic>210:
        break
    solve(sep,min(tic+279,monotonic()+145))
```
