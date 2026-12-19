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
N = 40
V = list(range(N))
edges = list(combinations(V, 2))
E = np.zeros((N, N), dtype=int)
for k, (i, j) in enumerate(edges, 1):
    E[i,j] = E[j,i] = k
X,Y = np.triu_indices(N,1)
assert list(zip(X,Y)) == edges

# For each edge, find the longest red alternating path if that one edge
# is made red. The prefix before the edge grows strictly outward; the
# suffix after it grows strictly inward. Their choices are disjoint.
def must_blue(red):
    m,n,_ = red.shape
    L,H,P,Q = [np.zeros(red.shape,np.uint8) for _ in range(4)]
    for w in range(2,n):
        i = np.arange(n-w); j = i+w
        L[:,i,j] = np.maximum(L[:,i+1,j],red[:,i+1,j]*(1+H[:,i+1,j]))
        H[:,i,j] = np.maximum(H[:,i,j-1],red[:,i,j-1]*(1+L[:,i,j-1]))
    for w in range(n-2,0,-1):
        a = np.arange(n-w-1); b = a+w
        P[:,a,b] = np.maximum(P[:,a,b+1],red[:,a,b+1]*(1+Q[:,a,b+1]))
        a = a+1; b = b+1
        Q[:,a,b] = np.maximum(Q[:,a-1,b],red[:,a-1,b]*(1+P[:,a-1,b]))
    return np.triu((L+P >= 8) | (H+Q >= 8),1)

def tr(a): return a.swapaxes(-1,-2)
def prod(a,b): return ((a@b)!=0).astype(np.uint8)

# Mark each possible position of a missing perimeter edge. All products
# are Boolean, with at most 40 summands per uint8 dot product.
def cycle_force(blue):
    U = np.triu(blue,1).astype(np.uint8)
    U2 = prod(U,U); U3 = prod(U2,U)
    f = prod(U2,U2) | prod(U,tr(U3)) | prod(tr(U3),U)
    f |= prod(prod(tr(U),U),tr(U2)) | prod(prod(tr(U2),U),tr(U))
    return np.triu(f.astype(bool),1)

def validate():
    rng = np.random.default_rng(470704)
    n = 12
    ij = list(combinations(range(n),2))
    seq = [0,9,1,8,2,7,3,6,4,5]
    for density in (.27,.55,.78):
        r = np.triu(rng.random((n,n))<density,1)
        b = np.triu(rng.random((n,n))<.42,1)
        fr = np.zeros_like(r); fb = np.zeros_like(b)
        for t in combinations(range(n),10):
            for rev in (0,1):
                p = [t[9-k if rev else k] for k in seq]
                es = [tuple(sorted(e)) for e in zip(p,p[1:])]
                missing = [e for e in es if not r[e]]
                for e in es if not missing else missing if len(missing)==1 else ():
                    fb[e] = True
        for t in combinations(range(n),5):
            es = [tuple(sorted((t[k-1],t[k]))) for k in range(5)]
            missing = [e for e in es if not b[e]]
            for e in es if not missing else missing if len(missing)==1 else ():
                fr[e] = True
        assert np.array_equal(fb,must_blue(r[None])[0])
        assert np.array_equal(fr,cycle_force(b[None])[0])
validate()

words = []
for t in combinations(range(18),9):
    if all(x<=2*k for k,x in enumerate(t)):
        w = np.zeros(18,bool); w[list(t)] = True
        words.append(w)
words = np.array(words)
assert len(words)==4862
def core(ids,cut):
    order = np.r_[np.arange(cut,18),np.arange(cut)]
    b = (words[ids][:,order,None] & ~words[ids][:,None,order]
         & (order[:,None]<order[None,:]))
    return np.triu(~(b|tr(b)),1)
good = {}
for cut in range(19):
    good[cut] = []
    for lo in range(0,len(words),256):
        ids = np.arange(lo,min(lo+256,len(words)))
        r = core(ids,cut)
        good[cut].extend(ids[~(must_blue(r)&r).any(axis=(1,2))].tolist())

# Given one perfect matching, its edges off alternating cycles are
# compulsory in *every* perfect matching. No other matching edge is fixed.
def matching(r,S,T):
    ok = ~r[np.ix_(S,T)]
    vs = [np.flatnonzero(row).tolist() for row in ok]
    mt = [-1]*9
    def augment(i,seen):
        for j in vs[i]:
            if j in seen: continue
            seen.add(j)
            if mt[j]<0 or augment(mt[j],seen):
                mt[j] = i
                return True
        return False
    if not all(augment(i,set()) for i in range(9)): return None
    d = np.zeros((9,9),bool)
    for i in range(9):
        for j in vs[i]:
            if mt[j] != i: d[i,mt[j]] = True
    for i in range(9):
        d |= d[:,i,None]&d[None,i,:]
    return [(S[i],T[j]) for j,i in enumerate(mt) if not d[i,i]]

def layout(u,v,inner):
    left,right = V[u+1:v],V[v+1:]+V[:u]
    arc,D,src,dst = (left,right,v,u) if inner else (right,left,u,v)
    C = sorted(arc)
    cut = 0 if inner else len(V[v+1:])
    assert arc[cut:]+arc[:cut]==C and len(C)==18 and len(D)==20
    # Forbidden all-blue triples on the opposite arc: both exclusive
    # neighborhoods are single levels and the occupied arc has a common.
    triples = []
    for x,y in combinations(D,2):
        for h,k in ((u,u),(v,v),(src,dst)):
            triples.append(((h,x),(x,y),(y,k)))
    pairs = [((u,x),(v,x)) for x in D]
    return arc,D,src,dst,C,cut,triples,pairs

def screen(u,v,inner):
    arc,D,src,dst,C,cut,triples,pairs = layout(u,v,inner)
    ids = np.array(good[cut],dtype=int)
    m = len(ids)
    r = np.zeros((m,N,N),bool); b = np.zeros_like(r)
    rr = core(ids,cut)
    r[:,np.ix_(C,C)[0],np.ix_(C,C)[1]] = rr | tr(rr)
    b[:,u,v] = b[:,v,u] = True
    for w in (u,v): b[:,w,C] = b[:,C,w] = True
    def flatten(es):
        return np.array([[int(E[i,j])-1 for i,j in row] for row in es])
    triples,pairs = flatten(triples),flatten(pairs)
    surv = []; reasons = Counter()
    while len(ids):
        nb = must_blue(r)
        nr = cycle_force(b)
        U = np.triu(b,1).astype(np.uint8)
        T = b.astype(np.uint8)
        c = T@T; a = U@U; d = c-a
        nr |= np.triu((c>18) | ((a>0)&(d>0)&((a>9)|(d>9))),1)
        deg = b.sum(axis=2)
        rd = r.sum(axis=2)
        saturated = deg>=27
        nr |= np.triu((saturated[:,:,None]|saturated[:,None,:]) & ~b,1)
        for w in (u,v):
            f = (rd[:,w]>=14)[:,None]&~r[:,w,:]
            f[:,w] = False
            nb[:,w,:] |= f
        nb = nb|tr(nb)
        br = b[:,X,Y]
        nrflat = nr[:,X,Y].copy()
        for clauses in (pairs,triples):
            colors = br[:,clauses]
            for k in range(clauses.shape[1]):
                unit = np.delete(colors,k,axis=2).all(axis=2)
                rows,cols = np.nonzero(unit)
                nrflat[rows,clauses[cols,k]] = True
        nr[:,X,Y] = nrflat
        nr = nr|tr(nr)
        impossible_match = np.zeros(len(ids),bool)
        for k,t in enumerate(ids):
            S = np.array(arc)[words[t]]
            T = np.array(arc)[~words[t]]
            match = matching(r[k]|nr[k],S,T)
            if match is None:
                impossible_match[k] = True
            else:
                for x,y in match: nb[k,x,y] = nb[k,y,x] = True
        r1 = r|nr; b1 = b|nb
        bad = (r1&b1).any(axis=(1,2))
        degfail = ((b1.sum(axis=2)>27).any(axis=1)
                   | (r1.sum(axis=2)[:,[u,v]]>14).any(axis=1))
        densityfail = r1.sum(axis=(1,2))>568
        remaining = np.ones(len(ids),bool)
        for key,f in (("color",bad),("matching",impossible_match),
                      ("degree",degfail),("peeling",densityfail)):
            reasons[key] += int((remaining&f).sum())
            remaining &= ~f
        fixed = ((r1==r)&(b1==b)).all(axis=(1,2))
        for k in np.flatnonzero(remaining&fixed):
            surv.append((int(ids[k]),r1[k].copy(),b1[k].copy()))
        f = remaining&~fixed
        ids,r,b = ids[f],r1[f],b1[f]
    return surv,reasons

branches = {}
for u,v in edges:
    if (u,v)>(39-v,39-u): continue
    for inner,sz in ((True,v-u-1),(False,39-v+u)):
        if sz!=18: continue
        key = (u,v,inner)
        survivors,reasons = screen(*key)
        branches[key] = survivors
        print("anchor / occupied arc / preclosure / postclosure:",u,v,
              "inner" if inner else "outer",sum(reasons.values())+len(survivors),
              len(survivors),dict(reasons),flush=True)
print("complete exclusions by propagation",sum(not x for x in branches.values()),
      "/",len(branches),"residual word queries",sum(map(len,branches.values())),
      "elapsed",round(monotonic()-start,1),flush=True)

def certificate(B):
    @lru_cache(None)
    def f(i,j,low,k):
        if not k: return 1
        if j-i<=k: return 0
        if low:
            return sum(f(i,h,False,k-1) for h in range(i+1,j) if not B[i,h])
        return sum(f(h,j,True,k-1) for h in range(i+1,j) if not B[h,j])
    A = np.triu(B.astype(np.int64),1)
    return tuple(sum(f(i,j,side,8) for i,j in edges if not B[i,j])
                 for side in (False,True)) + (int(((A@A@A@A)*A).sum()),)

def solver_for(key):
    u,v,inner = key
    arc,D,src,dst,C,cut,triples,pairs = layout(*key)
    e = E.tolist()
    s = Cadical195()
    add = s.add_clause
    pool = IDPool(start_from=781)
    def bound(xs,lo,hi):
        if lo:
            s.append_formula(CardEnc.atleast(xs,bound=lo,vpool=pool,
                                             encoding=EncType.seqcounter).clauses)
        if hi<len(xs):
            s.append_formula(CardEnc.atmost(xs,bound=hi,vpool=pool,
                                            encoding=EncType.seqcounter).clauses)
    add([e[u][v]])
    for w in (u,v):
        for x in C: add([e[w][x]])
        bound([e[w][x] for x in D],6,8)
    for cl in triples+pairs: add([-e[i][j] for i,j in cl])
    for w in V:
        if w not in (u,v): bound([e[w][x] for x in V if x!=w],0,27)
    inc = {x:[] for x in C}
    for x,y in combinations(C,2):
        z = pool.id()
        inc[x].append(z); inc[y].append(z)
        add([-z,e[x][y]])
    for xs in inc.values(): bound(xs,1,1)
    W = {(i,j):pool.id() for i,j in edges if j-i>=2}
    for i,h,j in combinations(V,3):
        add([-e[i][h],-e[h][j],W[i,j]])
        if h-i>=2 and j-h>=2: add([-W[i,h],-W[h,j],-e[i][j]])
    L,H = {},{}
    for w in range(1,N):
        for i in range(N-w):
            j=i+w
            for dic,opp,left in ((L,H,True),(H,L,False)):
                a = (i,j-1) if left else (i+1,j)
                b = (i+1,j) if left else (i,j-1)
                for k in range(2,min(10,w+1)+1):
                    rhs = [] if k==10 else [pool.id()]
                    if rhs: dic[i,j,k]=rhs[0]
                    if (*a,k) in dic: add([-dic[*a,k],*rhs])
                    if k==2: add([e[i][j],*rhs])
                    elif (*b,k-1) in opp: add([e[i][j],-opp[*b,k-1],*rhs])
    return s

# First finish the branches with fewest surviving words. A timeout is
# tracked per word and never promoted to an exclusion.
finished = [k for k,xs in branches.items() if not xs]
left = {}
nunsat = nunknown = 0
for key,sur in sorted(branches.items(),key=lambda z:len(z[1])):
    if not sur: continue
    if monotonic()>start+257: break
    s = solver_for(key)
    todo = []
    for t,r,b in sur:
        ass = (-(1+np.flatnonzero(r[X,Y]))).tolist()+(1+np.flatnonzero(b[X,Y])).tolist()
        todo.append((t,ass))
    for budget in (120,450,1200):
        pending = []
        for idx,(t,ass) in enumerate(todo):
            if monotonic()>start+262:
                pending.extend(todo[idx:]); break
            s.conf_budget(budget)
            ans = s.solve_limited(assumptions=ass)
            if ans is False: nunsat+=1
            elif ans is None: pending.append((t,ass)); nunknown+=1
            else:
                B=np.zeros((N,N),bool)
                for z in s.get_model():
                    if 1<=z<=780:
                        i,j=edges[z-1]; B[i,j]=B[j,i]=True
                counts=certificate(B)
                assert counts==(0,0,0)
                print("WITNESS symmetric blue masks",
                      [sum(1<<j for j in V if B[i,j]) for i in V],
                      "certificate",counts,flush=True)
                raise SystemExit
        todo=pending
        if not todo or monotonic()>start+262: break
    s.delete()
    if not todo: finished.append(key)
    else: left[key]=[t for t,ass in todo]
    print("SAT completion",key,"UNSAT words",len(sur)-len(todo),
          "unresolved",len(todo),flush=True)
print("Fully excluded packed (u,v,inside,outside):",
      sorted((u,v,18 if a else 0,0 if a else 18) for u,v,a in finished),
      "of 21; SAT word exclusions",nunsat,"limited-query timeouts",nunknown,
      "unresolved words incl untested",sum(map(len,branches.values()))-nunsat,
      flush=True)
```
