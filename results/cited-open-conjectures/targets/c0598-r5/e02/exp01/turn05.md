```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np
from pysat.solvers import Glucose4

# Continue the 5+5+unbounded+unbounded search. Retain the joint supports
# of C and D types. Types record ALL neighbors in A and B. Multiplicities
# and individual C--D edges are not fixed by a support.
n = 5
V = range(n)
pairs = list(combinations(V, 2))

def matrices():
    shapes = []
    for side in (0, 1):
        for k in range(1, 11):
            if side and not k % 2:
                continue
            shapes.append((tuple((side+i)%2 for i in range(k)), False))
    for k in range(4, 11, 2):
        shapes.append((tuple(i%2 for i in range(k)), True))
    def rec(h, a, b, es):
        if a == b == n:
            yield tuple(sum(1<<j for i,j in es if i == r) for r in V)
            return
        for z in range(h, len(shapes)):
            seq, cyc = shapes[z]
            if a+seq.count(0)>n or b+seq.count(1)>n:
                continue
            pos = [a,b]
            vs = []
            for side in seq:
                vs.append((side,pos[side]))
                pos[side] += 1
            links = list(zip(vs,vs[1:]))
            if cyc:
                links.append((vs[-1],vs[0]))
            ext = [(x,y) if s==0 else (y,x) for (s,x),(_,y) in links]
            yield from rec(z,*pos,es+ext)
    yield from rec(0,0,0,[])

# Six labeled vertices A0,A1,B0,B1,t,u. For each status e of tu,
# tabulate exactly which 4+4+4 bit signatures induce a P6.
bad = np.zeros((2,16,16,16), dtype=bool)
for order in permutations(range(6)):
    if order[0] > order[-1]:
        continue
    E = {tuple(sorted(e)) for e in zip(order,order[1:])}
    if not {(0,1),(2,3)} <= E:
        continue
    r = sum(1<<(2*i+j) for i in range(2) for j in range(2) if (i,2+j) in E)
    t,u = (sum(1<<i for i in range(4) if (i,v) in E) for v in (4,5))
    bad[int((4,5) in E),r,t,u] = True

def instance(R):
    T = [sum(1<<i for i in V if R[i]>>j&1) for j in V]
    quads = []
    for i,j in pairs:
        for p,q in pairs:
            s = sum(((R[v]>>w)&1)<<(2*h+k)
                    for h,v in enumerate((i,j)) for k,w in enumerate((p,q)))
            quads.append((i,j,p,q,s))
    rect = [((1<<i)|(1<<j),(1<<p)|(1<<q)) for i,j,p,q,s in quads if s in (6,9)]
    masks = [a for a in range(32) if a.bit_count()<=2]
    types = [(a,b) for a in masks for b in masks
             if any(not (a&x or b&y) for x,y in rect)]
    K = len(types)
    if not K:
        return None
    a,b = np.array(types).T
    # free[e,t,u] permits the indicated edge/nonedge in the projection
    # onto A+B+t+u. It checks every possible induced P6 there.
    free = np.ones((2,K,K),dtype=bool)
    for i,j,p,q,s in quads:
        sig = ((a>>i)&1) | (((a>>j)&1)<<1) | (((b>>p)&1)<<2) | (((b>>q)&1)<<3)
        free &= ~bad[:,s,sig[:,None],sig[None,:]]
    same = free[1]
    assert same.diagonal().all()
    # Guards c,d themselves need a commonly missed AB rectangle.
    common = np.zeros((K,K),dtype=bool)
    for x,y in rect:
        miss = ((a&x)==0) & ((b&y)==0)
        common |= miss[:,None] & miss[None,:]
    diff = free & common[None,:,:]
    joint = diff.any(axis=0)

    # For any guard g in A or B, list the possible pairs of anchor
    # vertices p,q in the other anchor clique for the required C4.
    req = []
    for rows,own,other in ((R,a,b),(T,b,a)):
        for g in V:
            ls = []
            for p,q in pairs:
                mask = (1<<p)|(1<<q)
                if rows[g]&mask:
                    continue
                L = ((own&(1<<g))==0)&((other&mask)==1<<p)
                H = ((own&(1<<g))==0)&((other&mask)==1<<q)
                if L.any() and H.any():
                    ls.append((L,H))
            req.append(ls)
    if any(not z for z in req):
        return None

    # Delete a type t if guards (g,t) cannot get even a single witness.
    # Both opposite types must allow a nonedge to t and an edge to each
    # other. Iterate because C and D obey the same necessary conditions.
    live = np.ones(K,dtype=bool)
    while True:
        keep = live.copy()
        for t in np.flatnonzero(live):
            ok = live & diff[0,t]
            if any(not any(same[np.ix_(ok&L,ok&H)].any() for L,H in ls)
                   for ls in req):
                keep[t] = False
        if not keep.any():
            return None
        if np.array_equal(keep,live):
            break
        live = keep
    ix = np.flatnonzero(live)
    K = len(ix)
    same = same[np.ix_(ix,ix)]
    diff = diff[:,ix,:][:,:,ix]
    joint = joint[np.ix_(ix,ix)]
    a,b = a[ix],b[ix]
    req = [[(L[ix],H[ix]) for L,H in ls] for ls in req]
    def ids(test, side):
        return (np.flatnonzero(test)+1+K*side).tolist()
    cnf = []
    fresh = 2*K
    for side in (0,1):
        for t,u in zip(*np.where(np.triu(~same,1))):
            cnf.append([-int(t)-1-side*K,-int(u)-1-side*K])
    for t,u in zip(*np.where(~joint)):
        cnf.append([-int(t)-1,-int(u)-1-K])

    for side in (0,1):
        for i in V:
            for j in V:
                cnf.append(ids(((a&(1<<i))==0)&((b&(1<<j))==0),side))
        # For each selected type t and each anchor guard g, require an
        # actual supported opposite type of each matching orientation.
        for t in range(K):
            for ls in req:
                choices = [-1-side*K-t]
                for L,H in ls:
                    lm,hm = L&diff[0,t],H&diff[0,t]
                    if not lm.any() or not hm.any() or not same[np.ix_(lm,hm)].any():
                        continue
                    fresh += 1
                    choices.append(fresh)
                    cnf.extend(([-fresh]+ids(lm,1-side),[-fresh]+ids(hm,1-side)))
                cnf.append(choices)
    with Glucose4(bootstrap_with=cnf) as sol:
        if sol.solve():
            model = set(sol.get_model())
            return K, [[types[ix[t]] for t in range(K) if t+1+s*K in model]
                       for s in (0,1)]
    return None

tested = Counter()
feasible = Counter()
for R in matrices():
    m = sum(r.bit_count() for r in R)
    if m < 7:
        continue  # already excluded by the weaker one-clique projection
    tested[m] += 1
    res = instance(R)
    if res is not None:
        feasible[m] += 1
        print("surviving AB:",R,"live types:",res[0],
              "joint support sizes:",list(map(len,res[1])),flush=True)
print("tested by edge count:",sorted(tested.items()))
print("joint support feasible by edge count:",sorted(feasible.items()))
```
