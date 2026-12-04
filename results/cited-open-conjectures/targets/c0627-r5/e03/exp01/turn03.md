```python
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from random import Random
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Search jointly over the support and the anchor, rather than choosing an
# anchor after sampling a support. Low terms are fixed to 0,1,2,3,4.
start = monotonic()
rng = Random(170003)
R = 17
V = [0] + [v for j in range(R) for v in range(1 << j, 2 << j)
           if v % (1 << max(0, j-2)) == 0]
H = [v for v in V if v > 4]
assert len(H) == 59
pool = IDPool()
sat = Solver(name="glucose4")
new = pool.id
cl = sat.add_clause
a, b, pres = {}, {}, {}
for v in V:
    if v <= 4:
        a[v,1] = new()
        b[v,1] = -a[v,1]
    else:
        pres[v] = new()
        for i in (1,2,3):
            a[v,i], b[v,i] = new(), new()
        cl([-a[v,1],pres[v]])
        for i in (1,2):
            cl([-a[v,i+1],a[v,i]])
        for i in (1,2,3):
            # b_i <=> present AND NOT a_(4-i)
            z, p, w = b[v,i],pres[v],a[v,4-i]
            cl([-z,p]); cl([-z,-w]); cl([z,-p,w])
for lits, bound in ((list(pres.values()),38),(list(a.values()),64)):
    sat.append_formula(CardEnc.equals(lits, bound=bound, vpool=pool,
                                      encoding=EncType.cardnetwrk).clauses)

# The A multiplicity is encoded in unary. For each coordinate, propagate
# its running sum modulo four and require residue zero at the end.
for j in range(R):
    old = [new() for _ in range(4)]
    cl([old[0]])
    for v in V:
        if not (v >> j) & 1:
            continue
        cap = 1 if v <= 4 else 3
        nxt = [new() for _ in range(4)]
        for s in range(4):
            for m in range(cap+1):
                clause = [-old[s],nxt[(s+m)%4]]
                if m: clause.append(-a[v,m])
                if m < cap: clause.append(a[v,m+1])
                cl(clause)
        old = nxt
    for s in (1,2,3):
        cl([-old[s]])

seen = set()
def forbid(left, right):
    # All translations and reflections that still give available masks.
    # A true exchange is preserved by these coordinate injections.
    union = 0
    for v in left+right: union |= v
    if not union: return
    lo = (union & -union).bit_length()-1
    width = union.bit_length()-lo
    vals = set(left+right)
    for rev in range(2):
        canon = {v: v >> lo for v in vals}
        if rev:
            canon = {v: int(f"{w:0{width}b}"[::-1],2) for v,w in canon.items()}
        for shift in range(R-width+1):
            ls = Counter(canon[v]<<shift for v in left)
            rs = Counter(canon[v]<<shift for v in right)
            if any(k not in a for k in ls.items()) or any(k not in b for k in rs.items()):
                continue
            c = tuple(sorted([-a[k] for k in ls.items()]+[-b[k] for k in rs.items()]))
            if c not in seen:
                seen.add(c)
                cl(list(c))

def local_cuts(x, width):
    U = [v for v in V if v < 1<<width]
    pack = {v: sum(((v>>i)&1)<<(4*i) for i in range(width)) for v in U}
    modmask = sum(3<<(4*i) for i in range(width))
    left = defaultdict(list)
    for t in combinations_with_replacement(U,x):
        if t.count(0)>1: continue
        left[sum(pack[v] for v in t)&modmask].append(t)
    for t in combinations_with_replacement(U,x+4):
        if t.count(0)>1 or any(t[i]==t[i+3] for i in range(len(t)-3)): continue
        for l in left.get(sum(pack[v] for v in t)&modmask,()):
            if not set(l).isdisjoint(t): continue
            union = 0
            for v in l+t: union |= v
            if union & 1: forbid(l,t)

def perm(t,sign):
    return [sum(((((s>>(2*i))&3) + sign*((t>>(2-i))&1))%4)<<(2*i)
                for i in range(3)) for s in range(64)]
minus = [perm(t,-1) for t in range(8)]
plus = [perm(t,1) for t in range(8)]
W = 120
digit = (1<<W)-1

def verify(model):
    m = set(model)
    high = tuple(v for v in H if pres[v] in m)
    caps = Counter({v:3 for v in high}) + Counter(range(5))
    A = Counter(v for k,z in a.items() for v in [k[0]] if z in m)
    assert sum(caps.values())==119 and sum(A.values())==64
    assert all(sum(n*((v>>j)&1) for v,n in A.items())%4==0 for j in range(R))
    buckets = [[] for _ in range(R)]
    for v,n in caps.items():
        j = max(v.bit_length()-1,0)
        t = (v<<2)>>j
        for i in range(n):
            buckets[j].append((v,t,i<A[v]))
    d = [1]+[0]*63
    e = d[:]
    trace = []
    for bucket in reversed(buckets):
        rows = []
        for v,t,is_a in bucket:
            p,shift = (plus[t],64) if is_a else (minus[t],1)
            rows.append((v,is_a,p,shift,d))
            d = [z | (d[k]<<shift) for z,k in zip(d,p)]
            e = [z + (e[k]<<W) for z,k in zip(e,minus[t])]
        trace.append(rows)
        d = d[::4]+[0]*48
        e = e[::4]+[0]*48
    layers = [x for x in range(52) if (d[0]>>(65*x+4))&1]
    N68 = (e[0]>>(68*W))&digit
    assert bool(layers)==bool(N68)
    cert = (high,tuple(sorted(A.items())),N68,tuple(layers))
    if not layers: return 52,cert,[]
    x = layers[0]
    paths = set()
    for trial in range(24):
        pos, s, L, U = 65*x+4,0,[],[]
        for rows in reversed(trace):
            s *= 4
            for v,is_a,p,shift,dp in reversed(rows):
                old = (dp[s]>>pos)&1
                take = pos>=shift and (dp[p[s]]>>(pos-shift))&1
                if take and (not old or trial==1 or (trial>1 and rng.getrandbits(1))):
                    (L if is_a else U).append(v)
                    pos,s = pos-shift,p[s]
                else:
                    assert old
        assert (pos,s,len(L),len(U))==(0,0,x,x+4)
        assert all((sum((v>>j)&1 for v in L)-sum((v>>j)&1 for v in U))%4==0
                   for j in range(R))
        paths.add((tuple(sorted(L)),tuple(sorted(U))))
    return x,cert,paths

best = -1
hist = Counter()
for cutoff in range(12):
    if cutoff in (1,2,3):
        local_cuts(cutoff,{1:6,2:6,3:4}[cutoff])
    print("cutoff",cutoff,"exchange clauses",len(seen),flush=True)
    while monotonic()-start < 230:
        sat.conf_budget(18000)
        ans = sat.solve_limited()
        if ans is None:
            print("conflict budget reached; not an infeasibility result",flush=True)
            break
        if not ans:
            print("UNSAT: all splits in the specified family have x <=",cutoff,flush=True)
            break
        x,cert,paths = verify(sat.get_model())
        hist[x] += 1
        if x>best:
            best=x
            print("new maximum minimum x",x,"high masks, A capacities, exact N68, layers:",
                  cert,flush=True)
        if x>cutoff:
            print("certified survivor of cutoff",cutoff,"minimum x",x,flush=True)
            break
        before=len(seen)
        for L,U in paths: forbid(L,U)
        assert len(seen)>before
    if ans is not True or best==52 or monotonic()-start>=230: break
print("exact model-check histogram (models can recur at successive cutoffs):",
      sorted(hist.items()),"total exchange clauses",len(seen),flush=True)
sat.delete()
```
