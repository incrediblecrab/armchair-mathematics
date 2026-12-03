```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
import time
import networkx as nx
from pysat.solvers import Solver

# Self-contained: no files from another sandbox run are needed.
START = 0
started = time.monotonic()
pc = int.bit_count

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def unions(rows):
    a = [0] * (1 << len(rows))
    for m in range(1, len(a)):
        b = m & -m
        a[m] = a[m ^ b] | rows[b.bit_length()-1]
    return a

trans = [tuple(sum(1 << p[j] for j in bits(r)) for r in range(32))
         for p in permutations(range(5))]
trees = defaultdict(list)
for n in range(1, 12):
    gs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for g in gs:
        color = nx.bipartite.color(g)
        for side in (0, 1):
            xs = [v for v in g if color[v] == side]
            ys = [v for v in g if color[v] != side]
            if len(xs) <= 5 and len(ys) <= 7:
                a = tuple(sum(1 << j for j,v in enumerate(xs) if g.has_edge(y,v))
                          for y in ys)
                trees[n].append((len(xs), a))

forests = set()
for n in range(1, 7):
    for x,a in trees[n]:
        for z,b in trees[12-n]:
            if x+z == 5:
                r = a + tuple(v << x for v in b)
                key = min(tuple(sorted(t[v] for v in r)) for t in trans)
                forests.add(tuple(sorted(key, key=lambda v: (pc(v),v))))

P, Us = [], []
groups = [defaultdict(int) for _ in range(32)]
col_ok = [[0]*6 for _ in range(5)]
for a in combinations_with_replacement([r for r in range(32) if pc(r)==3],3):
    for b in combinations_with_replacement([r for r in range(32) if pc(r)==4],2):
        rows = a+b
        U = tuple(sum(1 << i for i,r in enumerate(rows) if not r & J)
                  for J in range(32))
        if any(pc(U[J])+pc(J)>5 for J in range(1,32)):
            continue
        bit = 1 << len(P)
        P.append(rows)
        Us.append(U)
        for J in range(1,32):
            groups[J][pc(U[J]),pc(U[J]&7)] |= bit
        for j in range(5):
            for d in range(6-pc(U[1<<j])):
                col_ok[j][d] |= bit

@lru_cache(None)
def tables(d):
    demands = [sum(d[i] for i in bits(T)) for T in range(128)]
    shapes,caps = [],[]
    for I in range(128):
        cut = defaultdict(int)
        for T in range(1,128):
            k = pc(T),pc(T & ~I)
            cut[k] = max(cut[k],demands[T])
        valid = frozenset((a,b) for a in range(4) for b in range(5)
                          if all(v <= (3-a)*min(3,t)+a*min(3,z)
                                     +(4-b)*min(4,t)+b*min(4,z)
                                 for (t,z),v in cut.items()))
        shapes.append(valid)
        caps.append(tuple(max((a+b for a,b in valid if a <= 3-f),default=-100)
                          for f in range(4)))
    return shapes,caps

@lru_cache(None)
def eligible(i,J,cap):
    ans = 0
    for (u,f),g in groups[J].items():
        if i+pc(J)+u+cap[f] >= 10:
            ans |= g
    return ans

jobs = []
for H in sorted(forests):
    d = tuple(5-pc(r) for r in H)
    if min(d)<1:
        continue
    pool = (1 << len(P))-1
    for j in range(5):
        h = sum(r >> j & 1 for r in H)
        pool &= col_ok[j][max(0,5-h)]
    if not pool:
        continue
    shapes,caps = tables(d)
    if (0,0) not in shapes[0]:
        continue
    opt = {(i,j):[] for i,r in enumerate(H) for j in bits(r)}
    for I in range(1,128):
        seen = rep = 0
        for i in bits(I):
            rep |= seen & H[i]
            seen |= H[i]
        missing = 31 ^ seen
        for j in bits(seen & ~rep):
            i = next(i for i in bits(I) if H[i] >> j & 1)
            s = missing
            while True:
                J = s | (1 << j)
                m = pool & eligible(pc(I),J,caps[I])
                if m:
                    opt[i,j].append((I,J,m))
                if not s:
                    break
                s = (s-1) & missing
    common = pool
    for opts in opt.values():
        mask = 0
        for _,_,m in opts:
            mask |= m
        common &= mask
    if common:
        opt = [[(I,J,m) for I,J,m in opts if common & m] for opts in opt.values()]
        jobs.append((H,d,common,opt))

total = sum(pc(m) for _,_,m,_ in jobs)
assert (len(forests),len(P),len(jobs),total) == (357,3200,136,6094)
print("Rebuilt screen: 136 H, 6094 (H,P); elapsed",
      round(time.monotonic()-started,1), flush=True)

lift = [sum(1 << (7*i) for i in bits(I)) for I in range(128)]
@lru_cache(None)
def zero_masks(d,I,ban,t):
    sh = tables(d)[0][I]
    return tuple(lift[I]*w for w in range(1,128)
                 if pc(w)==t and not w & ban and (pc(w&7),pc(w>>3)) in sh)

def v(i,j):
    return 1+7*i+j

@lru_cache(None)
def base(d):
    cnf = []
    def exact(lits,k):
        cnf.extend([-x for x in c] for c in combinations(lits,k+1))
        cnf.extend(list(c) for c in combinations(lits,len(lits)-k+1))
    for i in range(7):
        exact([v(i,j) for j in range(7)],d[i])
    for j in range(7):
        exact([v(i,j) for i in range(7)],3 if j<3 else 4)
    for i in range(7):
        cnf.append([49+v(i,j) for j in range(7)])
        cnf.extend([-(49+v(i,j)),v(i,j)] for j in range(7))
    for j in range(7):
        cnf.extend([-(49+v(i,j)),-(49+v(k,j))] for i,k in combinations(range(7),2))
    # Sort the four unmatched columns lexicographically.
    last = 98
    for j in range(3,6):
        guard = []
        for i in range(7):
            a,b = v(i,j),v(i,j+1)
            cnf.append(guard+[a,-b])
            if i<6:
                last += 1
                cnf.append(guard+[a,b,last])
                cnf.append(guard+[-a,-b,last])
                guard = [-last]
    return cnf,last

def bad_rectangles(hu,pu,qu):
    bad = set()
    for I in range(128):
        x0,w0 = 31 ^ hu[I],127 ^ qu[I]
        for a in range(32):
            if not (a or I):
                continue
            x,w = x0 & ~pu[a],w0 & ~(a&7)
            if (x or w) and pc(I)+pc(a)+pc(x)+pc(w)>=10:
                bad.add(lift[I]*w)
    return bad

def matching(rows):
    def go(i,used):
        if i==len(rows):
            return ()
        for j in bits(rows[i] & ~used):
            z = go(i+1,used | (1<<j))
            if z is not None:
                return (j,)+z
        return None
    return go(0,0)

cuts = sorted((s for s in range(4096) if pc(s)<=2),key=lambda s:(pc(s),s))
def certificate(H,p,Q):
    mx,my = matching(p),matching(Q)
    assert mx is not None and my is not None
    diag = mx + tuple(5+j for j in my)
    full = [r | ((1 << (5+i)) if i<3 else 0) for i,r in enumerate(p)]
    full += [h | (q<<5) for h,q in zip(H,Q)]
    adj = []
    for u,r in enumerate(full):
        z = sum(1 << j for j,c in enumerate(diag) if r >> c & 1)
        assert z >> u & 1
        adj.append(z ^ (1<<u))
    indeg = [sum(r >> j & 1 for r in adj) for j in range(12)]
    assert sorted(indeg[:5]) in ([4,4,4,4,6],[4,4,4,5,5])
    assert indeg[5:]==[3]*7 and list(map(pc,adj))==[3]*5+[4]*7
    def reach(rows,u,S):
        seen = todo = 1 << u
        while todo:
            b = todo & -todo
            new = rows[b.bit_length()-1] & ~(seen | S)
            seen |= new
            todo = (todo ^ b) | new
        return seen
    counts = [0,0,0]
    failure = None
    for S in cuts:
        live = 4095 ^ S
        for u in bits(live):
            missed = live & ~reach(adj,u,S)
            if missed:
                if failure is None:
                    failure = (list(bits(S)),u,next(bits(missed)))
                break
        else:
            counts[pc(S)] += 1
    arcs,seps = [],[]
    for u,r in enumerate(adj):
        for j in bits(r):
            off = adj.copy()
            off[u] ^= 1 << j
            S = next(s for s in cuts if not s & ((1<<u)|(1<<j))
                     and not reach(off,u,s) & (1<<j))
            arcs.append((u,j))
            seps.append(list(bits(S)))
    return dict(H=H,P=p,Q=Q,diagonal=diag,arcs=arcs,indegrees=indeg,
                strong_deletion_counts=counts,first_failure=failure,arc_separators=seps)

def run():
    ix = 0
    stats = Counter()
    positive_H = set()
    for ih,(H,d,pool,opt) in enumerate(jobs):
        if ix+pc(pool)<=START:
            ix += pc(pool)
            continue
        cnf,last = base(d)
        hu = unions(H)
        zeros,disjs = {},{}
        with Solver(name="g4",bootstrap_with=cnf) as sat:
            def zero(m):
                nonlocal last
                if m not in zeros:
                    last += 1
                    zeros[m] = last
                    for b in bits(m):
                        sat.add_clause([-last,-(b+1)])
                return zeros[m]
            def disj(masks):
                nonlocal last
                lits = tuple(sorted(zero(m) for m in masks))
                if len(lits)==1:
                    return lits[0]
                if lits not in disjs:
                    last += 1
                    disjs[lits] = last
                    sat.add_clause([-last,*lits])
                return disjs[lits]
            for ip in bits(pool):
                if ix<START:
                    ix += 1
                    continue
                U = Us[ip]
                ipbit = 1<<ip
                terms = []
                for opts in opt:
                    masks = set()
                    for I,J,m in opts:
                        if not m & ipbit:
                            continue
                        u = U[J]
                        t = 10-pc(I)-pc(J)-pc(u)
                        if t<=0:
                            break
                        masks.update(zero_masks(d,I,u&7,t))
                    else:
                        assert masks
                        terms.append(disj(masks))
                first = True
                found = False
                while sat.solve(assumptions=terms):
                    model = {x for x in sat.get_model() if 1<=x<=49}
                    Q = tuple(sum(1<<j for j in range(7) if v(i,j) in model)
                              for i in range(7))
                    qu = unions(Q)
                    scores = [max(pc(I)+pc(J)+pc(U[J])
                                  +pc(127 & ~qu[I] & ~(U[J]&7))
                                  for I,J,m in opts if m & ipbit) for opts in opt]
                    assert len(scores)==10 and min(scores)>=10
                    stats["Q models checked"] += 1
                    bad = bad_rectangles(hu,unions(P[ip]),qu)
                    if first or not bad:
                        cert = certificate(H,P[ip],Q)
                        assert (cert["first_failure"] is None)==(not bad)
                        if not positive_H or not bad:
                            print("Hit at pair index",ix,"rectangle lower bounds",scores,
                                  "certificate",cert,flush=True)
                    if first:
                        stats["pairs with shared witnesses"] += 1
                        positive_H.add(ih)
                        first = False
                        last += 1
                        local = last
                        terms.append(local)
                    if not bad:
                        found = True
                        break
                    if 0 in bad:
                        break
                    # These strong-connectivity cuts apply only to this P.
                    for m in bad:
                        sat.add_clause([-local,*[b+1 for b in bits(m)]])
                if first:
                    stats["witness UNSAT"] += 1
                elif not found:
                    stats["witness SAT but strong UNSAT"] += 1
                else:
                    stats["certified counterexample"] += 1
                ix += 1
                if ix%1000==0:
                    print("Reached",ix,dict(stats),flush=True)
                if found or time.monotonic()-started>255:
                    print("Range",START,ix,"of",total,dict(stats),
                          "distinct witness-positive H",len(positive_H),flush=True)
                    return
    print("Range",START,ix,"of",total,dict(stats),"distinct witness-positive H",
          len(positive_H),"seconds",round(time.monotonic()-started,1),flush=True)

run()
```
