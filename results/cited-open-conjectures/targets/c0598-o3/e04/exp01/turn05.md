```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Minisat22

# Bounded-order branch: fix an induced Clebsch core and require every
# exterior vertex to touch it. Do NOT prescribe exterior adjacencies or
# limit how many vertices may have the same trace.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

V = range(16)
dirs = [1,2,4,8,15]
B = [sum(1 << (u^d) for d in dirs) for u in V]
D = [a | (1 << u) for u,a in enumerate(B)]
edges = [(u,v) for u,v in combinations(V,2) if B[u] >> v & 1]
rest = [65535 & ~(D[u]|D[v]) for u,v in edges]
match = [[(a,b) for a,b in edges if (r>>a)&(r>>b)&1] for r in rest]
assert all(len(p)==3 and r.bit_count()==6 for r,p in zip(rest,match))
ij = list(combinations(range(5),2))
forbid = {}
for p in permutations(range(6)):
    if p[0] < p[-1]:
        E = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
        key = sum(1<<j for j,ab in enumerate(ij) if ab in E)
        forbid[key] = forbid.get(key,0) | (1 << sum(1<<u for u in range(5) if (u,5) in E))
valid = np.ones((2,)*16,dtype=bool)
for T in combinations(V,5):
    key = sum(((B[T[i]]>>T[j])&1)<<h for h,(i,j) in enumerate(ij))
    for pat in bits(forbid.get(key,0)):
        sl = [slice(None)]*16
        for j,v in enumerate(T):
            sl[15-v] = pat>>j & 1
        valid[tuple(sl)] = False
domain = [int(x) for x in np.flatnonzero(valid.ravel()) if x]
def avoids(x):
    return sum(1<<i for i,(u,v) in enumerate(edges) if not ((x>>u | x>>v)&1))
high = [x for x in domain if avoids(x).bit_count()==15]
low = [x for x in domain if x not in high]
assert set(high)==set(B+D) and max(avoids(x).bit_count() for x in low)==6
assert all(avoids(B[v])==avoids(D[v]) for v in V)

# Test both choices for every high-trace pair, including two distinct
# vertices of the same trace. One-new-vertex P6s have already been excluded.
H = B+D
Q4 = list(combinations(V,4))
place = [ij.index((i,4)) for i in range(4)]
keys = np.array([sum(((B[q[i]]>>q[j])&1)<<h for h,(i,j) in enumerate(ij) if j<4)
                 for q in Q4],dtype=np.int32)
pats = np.array([[sum(((x>>v)&1)<<i for i,v in enumerate(q)) for q in Q4] for x in H])
expand = np.array([sum(((z>>i)&1)<<place[i] for i in range(4)) for z in range(16)])
lookup = np.array([forbid.get(i,0) for i in range(1024)],dtype=np.uint64)
pair_table = Counter()
exceptions = []
for i in range(32):
    bad = lookup[keys | expand[pats[i]]]
    for j in range(i,32):
        ok = tuple(b for b in (0,1) if not np.any(
            (bad >> (pats[j]+16*b).astype(np.uint64)) & np.uint64(1)))
        a,b = i%16,j%16
        expected = (B[a]>>b)&1
        pair_table[("equal" if a==b else "adjacent" if expected else "nonedge",ok)] += 1
        if a!=b and ok!=(expected,):
            exceptions.append((i,j,ok))
forced = not exceptions
print("HIGH_PAIR_COMPATIBILITY",dict(pair_table),"distinct_centers_forced",forced,
      "exceptions",exceptions[:8],flush=True)

# A low trace covers only those core guard edges it avoids. Use every
# inclusion-maximal coverage set, keeping two tokens per set: all demands
# below are at most two. This is an upper relaxation, not a graph model.
cover = sorted({avoids(x) for x in low},key=lambda m:-m.bit_count())
maximal = []
for x in cover:
    if x and all(x & ~y for y in maximal):
        maximal.append(x)
print("LOW_COVERAGE",len(low),"distinct_masks",len(cover),"maximal",
      dict(Counter(x.bit_count() for x in maximal)),flush=True)

class CoverSAT:
    def __init__(self,l):
        self.s = Minisat22()
        self.l = l
        variables = list(range(1,2*len(maximal)+1))
        self.s.append_formula(CardEnc.atmost(variables,bound=l).clauses)
        top = max(self.s.nof_vars(),len(variables))
        self.flags = []
        for j in range(40):
            choices = [2*i+h for i,m in enumerate(maximal) if m>>j&1 for h in (1,2)]
            flags = []
            for d in (1,2):
                top += 1
                f = top
                flags.append(f)
                if len(choices)<d:
                    self.s.add_clause([-f])
                elif d==1:
                    self.s.add_clause([-f]+choices)
                else:
                    # At least two selected: remove each one in turn.
                    for k in range(len(choices)):
                        self.s.add_clause([-f]+choices[:k]+choices[k+1:])
            self.flags.append(flags)
    def solve(self,dem):
        return self.s.solve(assumptions=[self.flags[j][d-1] for j,d in enumerate(dem) if d])

group = []
for pi in permutations(dirs):
    L = [0]*16
    for i in range(1,16):
        b = i&-i
        L[i] = L[i-b]^pi[b.bit_length()-1]
    group.extend(tuple(t^x for x in L) for t in V)
P = np.array(group,dtype=np.uint16)
lo = np.zeros((len(P),256),dtype=np.uint16)
hi = lo.copy()
for i in range(1,256):
    b = i&-i
    j = b.bit_length()-1
    lo[:,i] = lo[:,i-b] | (np.uint16(1)<<P[:,j])
    hi[:,i] = hi[:,i-b] | (np.uint16(1)<<P[:,j+8])

def partitions(n,cap):
    if n==0:
        yield ()
    for k in range(min(n,cap),0,-1):
        for p in partitions(n-k,k):
            yield (k,)+p

# Enumerate high-center multisets exactly up to the action of 2^4:S5.
# For a fixed integer partition choose the center sets of each multiplicity
# successively, retaining the stabilizer of all sets already chosen.
def center_multisets(t):
    for p in partitions(t,t):
        blocks = sorted(Counter(p).items(),reverse=True)
        a = [0]*16
        def rec(j,avail,stab):
            if j==len(blocks):
                yield tuple(a)
                return
            val,num = blocks[j]
            seen = set()
            for vs in combinations(bits(avail),num):
                mask = sum(1<<v for v in vs)
                if mask in seen:
                    continue
                imgs = lo[stab,mask&255] | hi[stab,mask>>8]
                seen.update(map(int,imgs))
                for v in vs:
                    a[v] = val
                yield from rec(j+1,avail^mask,stab[imgs==mask])
                for v in vs:
                    a[v] = 0
        yield from rec(0,65535,np.arange(1920))

def demand(a):
    out = []
    for M in match:
        # The core in this residue is 3K2. A high trace avoids the guards
        # iff its center lies in these six vertices. Its only possible core
        # neighbors here are its mate, and optionally the center itself.
        total = sum(a[u]+a[v] for u,v in M)
        if total<2:
            out.append(2-total)
            continue
        if forced:
            # Three mutually anticomplete components, each a join of the
            # two center modules. A hole wholly in one module needs size
            # >=4. One meeting both sides needs >=2 vertices on each side.
            possible = any((a[u] and a[v]) or max(a[u],a[v])>=3 for u,v in M)
        else:
            # With exactly two high vertices, a hole must use both. Their
            # core supports cannot lie in different matching components.
            possible = total>=3 or any(a[u]+a[v]>=2 for u,v in M)
        out.append(0 if possible else 1)
    return tuple(out)

cache = {}
solvers = {}
end = monotonic()+195
for n in range(19,28):
    m = n-16
    passed = Counter()
    checked = Counter()
    examples = {}
    complete = True
    for l in range(m+1):
        t = m-l
        if 15*t+6*l<80:
            continue
        if t not in cache:
            rows = []
            for a in center_multisets(t):
                rows.append((a,demand(a)))
                if monotonic()>end:
                    complete = False
                    break
            if not complete:
                break
            cache[t] = rows
        if l and l not in solvers:
            solvers[l] = CoverSAT(l)
        for a,dem in cache[t]:
            checked[l] += 1
            if monotonic()>end:
                complete = False
                break
            if sum(dem)>6*l or max(dem)>l:
                continue
            if l and not solvers[l].solve(dem):
                continue
            passed[l] += 1
            if l not in examples:
                examples[l] = ([(v,k) for v,k in enumerate(a) if k],
                               dict(Counter(dem)))
        if not complete:
            break
    print("ORDER",n,"RELAXATION_EXHAUSTED" if complete else "TIMEOUT",
          "high_multiset_orbits_checked_by_low_count",dict(checked),
          "orbits_passing_by_low_count",dict(passed),"first_examples",examples,flush=True)
    if not complete:
        break
for s in solvers.values():
    s.s.delete()
```
