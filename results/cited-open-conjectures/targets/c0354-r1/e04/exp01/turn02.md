```python
from pathlib import Path
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components, breadth_first_order, maximum_flow

t0 = monotonic()
work = Path("iu17-cvfprqsd")
with np.load(work / "profiles.npz") as f:
    U,D,F,up,down,w,rep = (f[k].astype(np.int32) for k in ("U","D","F","up","down","w","rep"))
N = len(U)
ids = np.arange(N, dtype=np.int32)
full = (1 << 17) - 1
pc = np.array([i.bit_count() for i in range(full+1)], dtype=np.int32)
def pid(a):
    return 9*((a>>2)&8191) + 3*pc[a&3] + pc[a>>15]

# We may extend each side separately to an inclusion-maximal feasible
# orbit-invariant shifted side. For an individually viable orbit A, its
# entire up/left cone can be added unless its forbidden partner is present.
# Indeed at every block endpoint k the up partner has prefix count
# k-|A cap [k]|+1 if A has a prefix one, and k otherwise. It therefore
# dominates every conflicting orbit. The down case is its reversed dual.
# Thus on viable orbits membership is exactly the negation of the partner's
# membership. Do NOT impose this equality starting at a nonviable orbit.
src, dst = [], []
def arcs(a,b):
    src.append(np.asarray(a,dtype=np.int32))
    dst.append(np.asarray(b,dtype=np.int32))
def implies(a,b):
    arcs(a,b)
    arcs(b^1,a^1)

# Signed node 2*v is the positive literal, 2*v+1 its negation.
# Variable zero is fixed false.
arcs([0],[1])
for arr,partner,boundary,dr in (
    (U,up,ids%3<2,1), (D,down,ids%9//3>0,-3)
):
    i = ids[arr!=0]
    x,b = 2*arr[i], 2*arr[partner[i]]
    implies(x,b^1)
    implies(b^1,x)
    i = ids[(arr!=0)&boundary]
    assert np.all(arr[i+dr])
    implies(2*arr[i],2*arr[i+dr])
    for k in range(16):
        i = ids[(arr!=0)&(((rep>>k)&3)==2)]
        j = pid(rep[i]^(3<<k))
        use = i!=j
        i,j = i[use],j[use]
        assert np.all(arr[j])
        implies(2*arr[i],2*arr[j])

nv = int(max(U.max(),D.max()))
shape = (2*nv+2,)*2
g = coo_matrix((np.ones(sum(map(len,src)),dtype=np.int32),
                (np.concatenate(src),np.concatenate(dst))),shape=shape).tocsr()
g.data[:] = 1
del src,dst
_,scc = connected_components(g, directed=True, connection="strong")
assert np.all(scc[::2]!=scc[1::2])
reach = np.zeros(shape[0],dtype=bool)
reach[breadth_first_order(g,1,return_predecessors=False)] = True
assert not np.any(reach[::2]&reach[1::2])

active = np.unique(np.r_[U,D])
mapping = np.zeros(shape[0],dtype=np.int32)
pairs = {}
for v in active:
    a = 2*int(v)
    if reach[a] or reach[a^1]:
        code = int(reach[a])
    else:
        s,t = int(scc[a]),int(scc[a^1])
        key = (min(s,t),max(s,t))
        if key not in pairs:
            pairs[key] = len(pairs)+1
        code = 2*pairs[key]+int(s>t)
    mapping[a],mapping[a^1] = code,code^1
M = len(pairs)
a,b = g.nonzero()
a,b = mapping[a],mapping[b]
keep = (a!=b)&(a!=0)&(b!=1)
a,b = a[keep],b[keep]
assert np.all(a>=2) and np.all(b>=2)
hard = np.unique(np.column_stack((a,b)),axis=0)
del g,a,b
um,dm = mapping[2*U],mapping[2*D]
truth = np.full(2*M+2,-1,dtype=np.int8)
truth[:2] = [0,1]
knownU,knownD = pc[rep&255]>=5, pc[rep>>9]<=3
for ls,vs in ((um,knownU),(dm,knownD)):
    truth[ls] = vs
    truth[ls^1] = ~vs
assert np.array_equal(truth[um],knownU) and np.array_equal(truth[dm],knownD)
assert np.all(truth[hard[:,0]]<=truth[hard[:,1]]) and np.all(truth>=0)

# Aggregate every reward on the same pair of unsigned variables into a
# four-entry table before taking a cut relaxation. Opposite rewards can
# cancel exactly here, which cannot happen in the original adder CNF.
const = 0
linear = Counter()
tables = defaultdict(lambda: [0]*4)
def unary(a,c):
    global const
    if a&1:
        const += c
        linear[a>>1] -= c
    else:
        linear[a>>1] += c
for i in np.flatnonzero(F):
    a,b,c = int(um[i]),int(dm[i]),int(w[i])
    if a==0 or b==0: continue
    if a==1 and b==1:
        const += c
    elif a==1 or b==1:
        unary(max(a,b),c)
    elif a==b:
        unary(a,c)
    elif a!=(b^1):
        a,b = sorted((a,b))
        tables[a>>1,b>>1][2*(1-(a&1))+(1-(b&1))] += c
quadratic = []
for (x,y),(g00,g01,g10,g11) in tables.items():
    const += g00
    linear[x] += g10-g00
    linear[y] += g01-g00
    c = g11-g01-g10+g00
    if c>0:
        quadratic.append((2*x,2*y,c))
    elif c<0:
        linear[x] += c
        quadratic.append((2*x,2*y+1,-c))
unary_terms = []
for x,c in linear.items():
    if c<0: const += c
    if c: unary_terms.append((2*x+int(c<0),abs(c)))
ut = np.array(unary_terms,dtype=np.int32).reshape(-1,2)
qt = np.array(quadratic,dtype=np.int32).reshape(-1,3)
bench = const + sum(c*int(truth[a]) for a,c in unary_terms) + sum(
    c*int(truth[a])*int(truth[b]) for a,b,c in quadratic)
assert bench==17298
np.savez_compressed(work/"maximal.npz", um=um,dm=dm,hard=hard,ut=ut,qt=qt,
                    const=const,M=M,benchmark=truth)
print("maximal-side Boolean variables, directed hard arcs, objective constant, unary and quadratic terms:",
      M,len(hard),const,len(ut),len(qt),flush=True)
print("weight forced present/ruled out among 25,966 intersection profiles:",
      int(w[(F!=0)&(um==1)&(dm==1)].sum()),
      int(w[(F!=0)&((um==0)|(dm==0))].sum()),flush=True)

# Exact cut upper bound. For a consistent Boolean assignment each directed
# arc a->b incurs its capacity iff a is true and b is false. Include its
# contrapositive too. Reward c*[a and b] loses c*[not a]+c*[a and not b].
# An unrestricted cut can only underestimate the minimum doubled loss.
S,T = 1,0
base = const + sum(c for a,c in unary_terms) + sum(c for a,b,c in quadratic)
inf = 4*(1+abs(base)+abs(const)+sum(c for a,b,c in quadratic)+sum(c for a,c in unary_terms))
aa,bb = hard[:,0].tolist(),hard[:,1].tolist()
cc = [inf]*len(aa)
def softarc(a,b,c):
    aa.extend((a,b^1))
    bb.extend((b,a^1))
    cc.extend((c,c))
for a,c in unary_terms: softarc(S,a,c)
for a,b,c in quadratic:
    softarc(S,a,c)
    softarc(a,b,c)
G = coo_matrix((np.array(cc,dtype=np.int64),(aa,bb)),shape=(2*M+2,)*2).tocsr()
del aa,bb,cc
ans = maximum_flow(G,S,T)
def bounds(cap,flow):
    res = cap-flow.flow
    res.eliminate_zeros()
    r = breadth_first_order(res,S,return_predecessors=False)
    on = np.zeros(G.shape[0],dtype=bool)
    on[r] = True
    assert not on[T]
    assert int(cap[on][:,~on].sum())==flow.flow_value
    return base-(int(flow.flow_value)+1)//2,len(r)-1
print("root offset, maximum flow, integer upper bound, non-source reachable literals:",
      base,ans.flow_value,*bounds(G,ans),flush=True)
print("exact conditional upper bounds (literal fixed to indicated value):",flush=True)
def idof(a): return int(pid(np.array([a]))[0])
# Maximum up/left orbit at a given cut with one fewer than majority.
# Its absence forces the whole side into the indicated Katona family.
seen = set()
for k in (8,6,10,4,12,2,14,16):
    mask = ((1<<(k//2))-1) | (full^((1<<k)-1))
    lit = int(um[idof(mask)])
    if lit<2 or lit in seen: continue
    seen.add(lit)
    row = []
    for z in (lit^1,lit):
        extra = coo_matrix(([inf,inf],([S,z^1],[z,T])),shape=G.shape).tocsr()
        cap = G+extra
        f = maximum_flow(cap,S,T)
        row.append(bounds(cap,f)[0])
    print("cut",k,"U literal",lit,"absent/present",row,flush=True)
    if monotonic()-t0>195: break
print("elapsed", round(monotonic()-t0,2),flush=True)
```
