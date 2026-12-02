```python
import itertools as it
import hashlib
import threading
import time
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Exhaust the 16-pair family, rather than sampling its interiors.
# A deficient rectangle has |U|+|T|=14. For a heavy-edge witness the
# unique crossing is the heavy edge. In either case every vertex in U,T
# must have at least four possible neighbors outside the opposite set.
n = 16
cells = [(range(6), range(5)), (range(6,11), range(5,11)),
         (range(11,16), range(11,16))]
ports = [[(cells[a][0][i],cells[(a+1)%3][1][i]) for i in range(z)]
         for a,z in enumerate((4,3,3))]
P = set(sum(ports, []))
internal = [(i,j) for L,R in cells for i in L for j in R]
pos = {e:i for i,e in enumerate(internal)}
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b
def mask(v):
    return sum(1 << i for i in v)
def rectmask(U,T):
    return sum(rowboard[i] & colboards[T] for i in bits(U))
def subsets_order(rows):
    a = [0]
    for r in rows:
        a += [x|r for x in a]
    return a
rowboard = [mask(ix for (k,j),ix in pos.items() if k==i) for i in range(n)]
colboard = [mask(ix for (k,j),ix in pos.items() if j==v) for v in range(n)]
colboards = subsets_order(colboard)
allE = set(internal)|P
Lfull = [mask(j for k,j in allE if k==i) for i in range(n)]
Rfull = [mask(i for i,k in allE if k==j) for j in range(n)]
portN = subsets_order([mask(j for k,j in P if k==i) for i in range(n)])
l_ok = np.array([mask(i for i,r in enumerate(Lfull) if (r & ~t).bit_count() >= 4)
                 for t in range(1<<n)],dtype=np.int32)
ts = [np.array([t for t in range(1<<n) if t.bit_count()==k],dtype=np.int32)
      for k in range(n+1)]
oks = [l_ok[t] for t in ts]
catalog = set()
pairs = 0
for u in range(1,1<<n):
    k = n-2-u.bit_count()
    if k < 1:
        continue
    forbidden = portN[u] | mask(j for j,r in enumerate(Rfull)
                                if (r & ~u).bit_count() < 4)
    t = ts[k]
    good = t[((t & forbidden)==0) & ((oks[k] & u)==u)]
    pairs += len(good)
    for x in good:
        catalog.add(rectmask(u,int(x)))
assert 0 not in catalog

def minimal_masks(masks):
    buckets = {}
    kept = []
    for m in sorted(set(masks),key=lambda x:(x.bit_count(),x)):
        if not any((s & m)==s for b in bits(m) for s in buckets.get(b,())):
            kept.append(m)
            b = min(bits(m), key=lambda k:len(buckets.get(k,())))
            buckets.setdefault(b,[]).append(m)
    return kept
# If C' is a proper subset of C, every expanding graph hits C'. So a
# unique selected edge in C must also be the unique selected edge in C'.
catalog = minimal_masks(catalog)
print("eligible rectangles, minimal distinct crossing masks, size histogram",
      pairs,len(catalog),sorted(Counter(m.bit_count() for m in catalog).items()),flush=True)
cellmask = [mask(pos[i,j] for i in L for j in R) for L,R in cells]

def solve_case(a,q,limit):
    # a=None is exact. A one-cell relaxation drops outside witness
    # blockers, outside matching conditions, and nonlocal expansion clauses.
    active = range(3) if a is None else [a]
    use = 0
    for t in active:
        use |= cellmask[t]
    psel = set(ports[0][:q+1]+ports[1][:q]+ports[2][:q])
    chosenL = {i for i,j in psel}
    chosenR = {j for i,j in psel}
    PL = {i for i,j in P}
    PR = {j for i,j in P}
    nbv = 0
    cnf = []
    def new():
        nonlocal nbv
        nbv += 1
        return nbv
    E = {k:new() for k in bits(use)}
    M = {k:new() for k in bits(use)}
    hL,hR = {},{}
    def atleast(v,d,gate=()):
        for c in it.combinations(v,len(v)-d+1):
            cnf.append([*gate,*c])
    def atmost(v,d,gate=()):
        for c in it.combinations(v,d+1):
            cnf.append([*gate,*(-x for x in c)])
    def vertex(ix,isport,matched):
        v = [E[k] for k in ix]
        d = 4-int(isport)
        h = new()
        atleast(v,d)
        atleast(v,d+1,(-h,))
        atmost(v,d,(h,))
        m = [M[k] for k in ix]
        if matched:
            cnf.extend([[-x] for x in m])
        else:
            cnf.append(m)
            atmost(m,1)
        return h
    for t in active:
        L,R = cells[t]
        for i in L:
            hL[i] = vertex([pos[i,j] for j in R],i in PL,i in chosenL)
        for j in R:
            hR[j] = vertex([pos[i,j] for i in L],j in PR,j in chosenR)
    if a is None:
        for i,j in psel:
            cnf.append([hL[i],hR[j]])
    for k in E:
        i,j = internal[k]
        cnf.extend([[-M[k],E[k]],[-M[k],hL[i],hR[j]]])
    for m in catalog:
        if (m & use)==m:
            cnf.append([E[k] for k in bits(m)])
    # Keep witnesses separately per edge: clipping to a cell can create
    # containments that are valid for that edge only.
    groups = {}
    for k in E:
        candidates = minimal_masks(m & use for m in catalog if (m>>k)&1)
        for m in candidates:
            groups.setdefault(m,[]).append(k)
    W = {k:[] for k in E}
    for m,ks in groups.items():
        w = new()
        atmost([E[k] for k in bits(m)],1,(-w,))
        for k in ks:
            W[k].append(w)
    for k in E:
        i,j = internal[k]
        cnf.append([-E[k],M[k],-hL[i],-hR[j],*W[k]])
    digest = hashlib.sha256(('\n'.join(' '.join(map(str,c))+' 0' for c in cnf)
                              +'\n').encode()).hexdigest()[:20]
    with Solver(name='g4', bootstrap_with=cnf, with_proof=True) as s:
        timer = threading.Timer(limit,s.interrupt)
        timer.start()
        start = time.monotonic()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("cell/q",a,q,"vars/clauses",nbv,len(cnf),"result",ans,
              "seconds",round(time.monotonic()-start,2),"cnf",digest,flush=True)
        if ans is False:
            proof = s.get_proof() or []
            # Glucose may omit the last empty clause, including when unit
            # propagation refutes the input without any search.
            with Solver(name='g3', bootstrap_with=cnf) as check:
                count = 0
                for line in [*proof,'0']:
                    if line.startswith('d '):
                        continue
                    cl = list(map(int,line.split()))[:-1]
                    ok,_ = check.propagate(assumptions=[-x for x in cl])
                    assert not ok, ("not RUP",a,q,count,cl)
                    check.add_clause(cl)
                    count += 1
            print("checked RUP additions",count,flush=True)
        if ans and a is None:
            v = set(s.get_model())
            graph = P|{internal[k] for k in E if E[k] in v}
            matching = psel|{internal[k] for k in M if M[k] in v}
            B = [mask(j for i,j in graph if i==v) for v in range(n)]
            J = [dict(matching)[i] for i in range(n)]
            print("CANDIDATE B,M",B,J,flush=True)
            inv = {j:i for i,j in enumerate(J)}
            A = [mask(inv[j] for j in bits(r) if j!=J[i]) for i,r in enumerate(B)]
            Dels = [mask(S) for d in range(3) for S in it.combinations(range(n),d)]
            def reach(rows,x,s):
                seen = 1<<x
                while True:
                    z = seen
                    for i in bits(seen):
                        z |= rows[i]
                    z &= ~s
                    if z==seen:
                        return z
                    seen=z
            full=(1<<n)-1
            for s0 in Dels:
                assert all(reach(A,i,s0)==full^s0 for i in bits(full^s0))
            assert all(A[i].bit_count()!=3 or sum((x>>i)&1 for x in A)!=3 for i in range(n))
            cert=[]
            for i,r in enumerate(A):
                for j in bits(r):
                    A[i] ^= 1<<j
                    for s0 in Dels:
                        if s0 & ((1<<i)|(1<<j)):
                            continue
                        u=reach(A,i,s0)
                        if not ((u>>j)&1):
                            assert s0.bit_count()==2
                            nr=mask(c for c in range(n) if any((B[b]>>c)&1
                                    and (b,c)!=(i,J[j]) for b in bits(u)))
                            assert (mask(inv[c] for c in bits(nr)) & ~u)==s0
                            cert.append((i,j,u,s0))
                            break
                    else:
                        raise AssertionError(("removable",i,j))
                    A[i] ^= 1<<j
            print("137 deletion sets passed; digraph rows; edge,U,S certificates",A,cert)
        return ans

for q in range(4):
    # Port permutations normalize each selected bundle to its prefix.
    # Cell balance forces the three selected counts to be q+1,q,q.
    for a in (2,0,1):
        if solve_case(a,q,6) is False:
            print("excluded port orbit by cell relaxation",q,a,flush=True)
            break
    else:
        solve_case(None,q,25)
```
