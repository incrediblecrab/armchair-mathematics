```python
from itertools import combinations, islice
from collections import Counter
from time import monotonic
import random
import numpy as np
from pysat.formula import IDPool
from pysat.solvers import Minisat22

start = monotonic()
rng = random.Random(41302)
cap = (4,3,3,3,3,3,3,3)
def red(a,b):
    return (a-b) % 8 in (1,4,7)

# Every pair of overlapping maximal blue type-cliques gives a necessary
# constraint. Denote their private parts by A,B and the intersection by U.
# Even treating *all* A-B edges as red, the projection must avoid AP11.
cliques = [frozenset(c) for c in combinations(range(8),3)
           if all(not red(a,b) for a,b in combinations(c,2))]
assert len(cliques) == 8

def masklist(n,k):
    return [sum(1<<j for j in c) for c in combinations(range(n),k)]

def relaxed_longest(w):
    # w is positions x words; 0=A, 1=B, 2=U. Count edges, not vertices.
    n,m = w.shape
    row = np.zeros((n,m),np.uint8)
    col = np.zeros_like(row)
    for d in range(1,n):
        x,y = w[:-d],w[d:]
        ok = (x==y) | (x==2) | (y==2)
        a = (col[d:]+1)*ok
        b = (row[:-d]+1)*ok
        np.maximum(row[:-d],a,out=row[:-d])
        np.maximum(col[d:],b,out=col[d:])
    return row.max(axis=0)+1

def profiles(w,skip):
    # Bit i from the MSB records whether the ith retained vertex is universal.
    z = np.zeros(w.shape[1],np.uint16)
    for r in w:
        z = np.where(r==skip,z,2*z+(r==2))
    return z

cache = {}
def relation(a,b,u):
    key = a,b,u
    if key in cache:
        return cache[key]
    n = a+b+u
    au = masklist(a+u,u)
    bu = masklist(b+u,u)
    ra = np.zeros(1<<(a+u),np.int32)
    rb = np.zeros(1<<(b+u),np.int32)
    ra[au] = np.arange(len(au))
    rb[bu] = np.arange(len(bu))
    rel = np.zeros((len(au),len(bu)),bool)
    ab = np.ones((len(masklist(a+b,a)),a+b),np.uint8)
    for i,c in enumerate(combinations(range(a+b),a)):
        ab[i,list(c)] = 0
    groups = combinations(range(n),u)
    good = total = 0
    while part := list(islice(groups,max(1,9000//len(ab)))):
        w = np.full((len(part),n,len(ab)),2,np.uint8)
        for i,c in enumerate(part):
            rest = [j for j in range(n) if j not in c]
            w[i,rest,:] = ab.T
        w = np.ascontiguousarray(w.transpose(1,0,2).reshape(n,-1))
        ok = relaxed_longest(w)<=10
        total += len(ok)
        good += int(ok.sum())
        if ok.any():
            q = w[:,ok]
            rel[ra[profiles(q,1)],rb[profiles(q,0)]] = 1
    print("A,B,U",key,"safe ternary orders",good,"/",total,
          "extendible pairs of clique profiles",int(rel.sum()),"/",rel.size,
          flush=True)
    cache[key] = (au,bu,rel)
    return cache[key]

# Label identical copies in their order of appearance; this loses no words.
typ = tuple(t for t in range(8) for _ in range(cap[t]))
verts = range(25)
pool = IDPool()
sat = Minisat22()
def add(cl):
    sat.add_clause(cl)
def lt(v,w):
    assert v != w
    return pool.id(('lt',v,w)) if v<w else -pool.id(('lt',w,v))
for v,w in combinations(verts,2):
    if typ[v]==typ[w]:
        add([lt(v,w)])
for v,w,x in combinations(verts,3):
    add([-lt(v,w),-lt(w,x),lt(v,x)])
    add([lt(v,w),lt(w,x),-lt(v,x)])
add([lt(typ.index(1),typ.index(7))])  # type negation, not order reversal

CV = [[v for v in verts if typ[v] in c] for c in cliques]
slots = {}
for h,vs in enumerate(CV):
    n = len(vs)
    # A vertex occupies exactly one slot. Pigeonhole plus pair exclusions
    # then gives one vertex per slot. Prefix indicators tie ranks to lt.
    for v in vs:
        s = [pool.id(('slot',h,v,i)) for i in range(n)]
        slots[h,v] = s
        add(s)
        for x,y in combinations(s,2):
            add([-x,-y])
        seen = [pool.id(('seen',h,v,i)) for i in range(n)]
        for i in range(n):
            add([-s[i],seen[i]])
            add([-seen[i],s[i]]+([seen[i-1]] if i else []))
            if i:
                add([-seen[i-1],seen[i]])
    for i in range(n):
        for v,w in combinations(vs,2):
            add([-slots[h,v][i],-slots[h,w][i]])
        if i<n-1:
            for v in vs:
                for w in vs:
                    if w!=v:
                        add([-pool.id(('seen',h,v,i)),pool.id(('seen',h,w,i)),lt(v,w)])

qs = {}
def indicators(h,U,masks):
    key = h,U
    if key not in qs:
        vs = CV[h]
        n = len(vs)
        qq = {}
        for m in masks:
            z = pool.id(('profile',h,tuple(sorted(U)),m))
            qq[m] = z
            for i in range(n):
                bit = (m>>(n-1-i))&1
                add([-z]+[slots[h,v][i] for v in vs if (typ[v] in U)==bool(bit)])
        add(list(qq.values()))
        qs[key] = qq
    return [qs[key][m] for m in masks]

pairs = 0
for h,j in combinations(range(len(cliques)),2):
    U = cliques[h] & cliques[j]
    if not U:
        continue
    u = sum(cap[t] for t in U)
    a,b = len(CV[h])-u,len(CV[j])-u
    if a>b:
        a,b,h,j = b,a,j,h
    ma,mb,rel = relation(a,b,u)
    qa,qb = indicators(h,U,ma),indicators(j,U,mb)
    # Allowed-neighbour clauses are often shorter than all forbidden pairs.
    for i,x in enumerate(qa):
        inds = np.flatnonzero(rel[i])
        if len(inds)<len(qb):
            add([-x]+[qb[t] for t in inds])
    for j2,y in enumerate(qb):
        inds = np.flatnonzero(rel[:,j2])
        if len(inds)<len(qa):
            add([-y]+[qa[t] for t in inds])
    pairs += 1
print("overlapping clique pairs",pairs,"SAT vars",sat.nof_vars(),
      "clauses",sat.nof_clauses(),"setup seconds",round(monotonic()-start,1),flush=True)

best = 26
bestw = None
def separate(order):
    global best,bestw
    w = tuple(typ[v] for v in order)
    A = [[0]*25 for _ in verts]
    B = [[0]*25 for _ in verts]
    roots = []
    longest = 1
    for d in range(1,25):
        for i in range(25-d):
            j = i+d
            if not red(w[i],w[j]):
                A[i][j] = max(2,1+max((B[h][j] for h in range(i+1,j)),default=0))
                B[i][j] = max(2,1+max(A[i][i+1:j],default=0))
                longest = max(longest,A[i][j])
                if A[i][j]>=11:
                    roots.append((i,j))
    if longest<best:
        best,bestw = longest,w
        print("best model",best,''.join(map(str,w)),flush=True)
    cuts = set()
    for i0,j0 in roots:
        for rep in range(5):
            i,j = i0,j0
            idx = [i,j]
            for rem in range(10,1,-1):
                if rem%2==0:
                    i = rng.choice([h for h in range(i+1,j) if B[h][j]>=rem])
                    idx.append(i)
                else:
                    j = rng.choice([h for h in range(i+1,j) if A[i][h]>=rem])
                    idx.append(j)
            seq = [order[t] for t in sorted(idx)]
            # With labelled copies these ten comparisons force that same
            # 11-subset in the same blue-path order. Same-type ones are fixed.
            cut = tuple(sorted(-lt(v,w) for v,w in zip(seq,seq[1:]) if typ[v]!=typ[w]))
            cuts.add(cut)
    return longest,cuts

hist = Counter()
ncuts = 0
status = "budget reached, not UNSAT"
while monotonic()-start<250:
    sat.conf_budget(1800)
    ans = sat.solve_limited()
    if ans is None:
        continue
    if not ans:
        status = "UNSAT on whole Wagner family"
        break
    pos = set(v for v in sat.get_model() if v>0)
    def before(v,w):
        k = lt(v,w)
        return (abs(k) in pos)==(k>0)
    order = sorted(verts,key=lambda w:sum(before(v,w) for v in verts if v!=w))
    assert all(before(v,w) for v,w in combinations(order,2))
    length,cuts = separate(order)
    hist[length] += 1
    if not cuts:
        status = "witness"
        break
    for cut in cuts:
        add(list(cut))
    ncuts += len(cuts)
print("SAT",status,"models by exact longest",sorted(hist.items()),
      "learned path clauses",ncuts,"conflicts",sat.accum_stats()['conflicts'],flush=True)
sat.delete()
if bestw is not None:
    w = np.asarray(bestw)
    path = [0,10,1,9,2,8,3,7,4,6,5]
    count = 0
    first = None
    subs = combinations(verts,11)
    while chunk := list(islice(subs,18000)):
        q = np.array(chunk,np.uint8)[:,path]
        diff = (w[q[:,1:]]-w[q[:,:-1]])%8
        ok = ~((diff==1)|(diff==4)|(diff==7)).any(axis=1)
        count += int(ok.sum())
        if first is None and ok.any():
            first = (q[np.flatnonzero(ok)[0]]+1).tolist()
    tri = sum(all(red(bestw[i],bestw[j]) for i,j in combinations(s,2))
              for s in combinations(verts,3))
    print("independent certificate check: word",''.join(map(str,bestw)),
          "red triangles",tri,"blue AP11 subsets",count,"first traversal",first,flush=True)
    assert tri==0 and (count==0)==(best<=10)
```
