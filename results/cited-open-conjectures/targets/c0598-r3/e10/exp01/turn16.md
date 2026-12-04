```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Cap 7, (4,4). The clean case is finished. On BOTH shores each anchor
# now sees one or two of the eight extras, and the internal edges form
# a matching on the anchors with only one extra incidence.
# Generate one shore by its column multiset (including empty columns).
# For an escape P3 the two other vertices must cover all nonneighbors
# of the anchor on that shore. Positions with zero A-mask are allowed.
start=monotonic()
def bits(m):
    while m:
        t=m&-m; yield t.bit_length()-1; m-=t
ren=[[sum(1<<p[j] for j in bits(m)) for m in range(16)] for p in permutations(range(4))]
def marks(k):
    return [(0,1),(2,3)][:k]
def profiles(k):
    mm=set(marks(k)); partner=[0]*4
    for i,j in mm: partner[i]=1<<j; partner[j]=1<<i
    autos=[tr for tr in ren if {tr[(1<<i)|(1<<j)] for i,j in mm}==
                               {(1<<i)|(1<<j) for i,j in mm}]
    layer={()}
    for a in range(4):
        nxt=set()
        for v in layer:
            padded=(0,)*(8-len(v))+v
            for cnt in ([1] if partner[a] else [1,2]):
                for js in combinations(range(8),cnt):
                    u=list(padded)
                    for j in js: u[j]|=1<<a
                    nxt.add(tuple(sorted(x for x in u if x)))
        layer=nxt
    good=[]
    for col in layer:
        if col!=min(tuple(sorted(tr[x] for x in col)) for tr in autos): continue
        masks=[1,2,4,8]+list(col)+[0]*(12-len(col))
        if all(any(not (s|t)&(1<<a) and not (15&~((1<<a)|partner[a]|s|t))
                   for s,t in combinations(masks,2)) for a in range(4)):
            good.append((0,)*(8-len(col))+col)
    return sorted(good)
prof=[profiles(k) for k in range(3)]
print("four-shore profile counts by matching size",list(map(len,prof)),flush=True)

# Work incrementally on all pairs of matching sizes. Select a shore type
# on each side, but fix the order of the eight columns only on side A.
# On B, allow every relative alignment, with repeated masks indistinguishable.
N=24; A=range(4); B=range(4,8); O=range(8,24); X=range(16,24)
V={e:i+1 for i,e in enumerate(combinations(range(N),2))}
def E(i,j): return V[min(i,j),max(i,j)]
ij6=list(combinations(range(6),2))
def build(ka,kb):
    C=[]; nv=len(V); fixed={}
    def new():
        nonlocal nv
        nv+=1; return nv
    def add(ls):
        cs=[]
        for z in ls:
            if abs(z) in fixed:
                if fixed[abs(z)]==(z>0): return
            else: cs.append(z)
        C.append(cs)
    def bound(vs,k):
        nonlocal nv
        if k<0: C.append([])
        elif k<len(vs):
            ca=CardEnc.atmost(vs,k,top_id=nv,encoding=EncType.seqcounter)
            nv=ca.nv; C.extend(ca.clauses)
    for a,b in combinations(range(8),2):
        fixed[E(a,b)]=(a<4<=b or (a,b) in marks(ka) or (a-4,b-4) in marks(kb))
    for a,r in product(range(8),range(8,16)): fixed[E(a,r)]=r==a+8
    C.extend([v if t else -v] for v,t in fixed.items())
    for y in X: C.append([E(a,y) for a in range(8)])
    for a in range(8): C.append([E(a,y) for y in X])
    for i in range(N):
        vs=[E(i,j) for j in range(N) if i!=j]
        bound([v for v in vs if v not in fixed],7-sum(fixed.get(v,False) for v in vs))
    def side(side,k):
        off=side*4
        # A profile is chosen in its canonical anchor labeling. The
        # matchings are fixed; the two anchor labelings are independent.
        sel=[new() for _ in prof[k]]
        C.append(sel)
        for t,col in zip(sel,prof[k]):
            if side==0:
                for a,x in product(range(4),range(8)):
                    C.append([-t,E(a,16+x) if col[x]>>a&1 else -E(a,16+x)])
        if side==1:
            val={}
            for y,m in product(X,range(16)):
                v=new(); val[y,m]=v
                ls=[E(a+off,y) if m>>a&1 else -E(a+off,y) for a in range(4)]
                C.extend([[-v,l] for l in ls]); C.append([v]+[-l for l in ls])
            # Shared threshold flags count occurrences; exact profile is
            # enforced by all its lower bounds, since counts sum to eight.
            flags={}
            for m in range(16):
                counts={col.count(m) for col in prof[k]}-{0}
                for cnt in counts:
                    flag=new(); flags[m,cnt]=flag
                    vs=[val[y,m] for y in X]
                    nonlocal_nv=CardEnc.atleast(vs,cnt,top_id=nvbox[0] if False else getnv(),
                                               encoding=EncType.seqcounter)
                    bump(nonlocal_nv.nv)
                    C.extend([[-flag]+cl for cl in nonlocal_nv.clauses])
            for t,col in zip(sel,prof[k]):
                for m,cnt in Counter(col).items(): C.append([-t,flags[m,cnt]])
        return sel
    def getnv(): return nv
    def bump(v):
        nonlocal nv
        nv=max(nv,v)
    sa=side(0,ka); sb=side(1,kb)
    # A globally private x has no B neighbors (or, on B, no A
    # neighbors). For each designated x encode the necessary escape.
    # Both orientations x-y-z are covered. Conditional implications
    # from x-y-z are only for induced paths in the completed graph.
    for a in range(8):
        x=8+a; shore=A if a<4 else B; opp=B if a<4 else A
        need=[u for u in shore if u!=a and not fixed[E(a,u)]]
        opts=[]
        for y,z in permutations([i for i in O if i!=x],2):
            if any(fixed.get(E(a,i)) for i in (y,z)): continue
            if any(all(fixed.get(E(u,i)) is False for i in (y,z)) for u in need): continue
            w=new(); opts.append(w)
            for l in (E(x,y),E(y,z),-E(x,z),-E(a,y),-E(a,z)): add([-w,l])
            for u in need: add([-w,E(u,y),E(u,z)])
            ms=[]
            for b in opp:
                if fixed.get(E(b,y)) or fixed.get(E(b,z)): continue
                missing=new()
                add([-missing,-E(b,y)]); add([-missing,-E(b,z)])
                add([missing,E(b,y),E(b,z)])
                ms.append(missing)
                # If b misses y,z, prefix any neighbor of b missing a and
                # all three outsiders to b-a-x-y-z: this would be a P6.
                # Conversely, extending beyond z to an outsider u missing
                # a,x,y forces b-u by b-a-x-y-z-u.
                for u in O:
                    if u in (x,y,z): continue
                    add([-w,-missing,-E(b,u),E(a,u),E(x,u),E(y,u),E(z,u)])
                    add([-w,-missing,-E(z,u),E(a,u),E(x,u),E(y,u),E(b,u)])
            C.append([-w]+ms)
        C.append(opts)
    F=[0]*N; P=[0]*N
    for (i,j),v in V.items():
        if fixed.get(v) is True: F[i]|=1<<j; F[j]|=1<<i
        if fixed.get(v) is not False: P[i]|=1<<j; P[j]|=1<<i
    def cut(path):
        return tuple(sorted((1 if j-i>1 else -1)*E(path[i],path[j])
                   for i,j in ij6 if E(path[i],path[j]) not in fixed))
    cuts=set()
    def seed(path,can,spent):
        if len(path)==6:
            if path[0]<path[-1]: cuts.add(cut(path))
            return
        i=path[-1]
        for j in bits(can&(F[i] if spent else P[i])):
            seed(path+[j],can&~F[i]&~(1<<j),spent or not (F[i]>>j&1))
    for i in range(N): seed([i],((1<<N)-1)^(1<<i),False)
    C.extend(cuts)
    return C,sa,cut

def run(ka,kb,secs):
    C,sa,cut=build(ka,kb)
    excluded=[]; pending=[]; models=0; local=[]
    with Solver(name='cadical195',bootstrap_with=C) as S:
        stop=min(start+272,monotonic()+secs)
        for t,sel in enumerate(sa):
            until=min(stop,monotonic()+max(.25,(stop-monotonic())/(len(sa)-t)))
            while monotonic()<until:
                S.conf_budget(300); ans=S.solve_limited(assumptions=[sel])
                if ans is None: continue
                if not ans:
                    excluded.append(t); S.add_clause([-sel]); break
                pos={v for v in S.get_model() if v>0}
                g=[0]*N; models+=1
                for (i,j),v in V.items():
                    if v in pos: g[i]|=1<<j; g[j]|=1<<i
                batch=set()
                def walk(path,can):
                    if len(path)==6:
                        if path[0]<path[-1]: batch.add(cut(path))
                        return
                    nb=g[path[-1]]
                    for j in bits(nb&can):
                        walk(path+[j],can&~nb)
                        if len(batch)>=350: break
                for i in range(N):
                    walk([i],((1<<N)-1)^(1<<i))
                    if len(batch)>=350: break
                if not batch:
                    local.append((t,g)); break
                for cl in batch: S.add_clause(cl)
            else: pending.append(t)
    print("matching sizes",ka,kb,"local UNSAT",len(excluded),"model visits",models,
          "pending",pending,"P6-free local models (not kernel tested)",local[:1],
          "local model indices",[t for t,g in local],flush=True)

for ka,kb in ((0,0),(0,1),(1,1),(0,2),(1,2),(2,2)):
    if monotonic()<start+268: run(ka,kb,37)
    else: print("not run",ka,kb)
```
