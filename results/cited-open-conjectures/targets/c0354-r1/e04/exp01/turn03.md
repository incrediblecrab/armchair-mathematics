```python
from collections import Counter, defaultdict
from math import comb
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix, save_npz, load_npz
from scipy.sparse.csgraph import connected_components, breadth_first_order, maximum_flow

start = monotonic()
n, target = 17, 17299
full = (1 << n) - 1
def K(m):
    r = m - m % 2
    return (1 << (m-r)) * sum(comb(r,j) for j in range(r//2+1,r+1))
P = max(K(m)*K(n-m) for m in range(2,16))
assert P == target-1

# Rebuild from scratch: no artifact from an earlier sandbox is needed.
pc = np.fromiter((i.bit_count() for i in range(full+1)), np.int32)
hi = np.fromiter((1 << (i.bit_length()-1) if i else 0 for i in range(full+1)), np.int32)
N = 9*8192
ids = np.arange(N,dtype=np.int32)
l,r = ids%9//3,ids%3
rep = ((ids//9)<<2) | ((1<<l)-1) | (((1<<r)-1)<<15)
w = (1+(l==1).astype(np.int32))*(1+(r==1).astype(np.int32))
def pid(a): return 9*((a>>2)&8191)+3*pc[a&3]+pc[a>>15]
assert np.array_equal(pid(rep),ids) and w.sum()==1<<n
c = full^rep
b,e = c|(rep&-rep), c^hi[c]
up,down = pid(b),pid(e)
cuts = (0,*range(2,16),17)
okU = np.logical_or.reduce([pc[rep&((1<<k)-1)]>pc[b&((1<<k)-1)] for k in cuts])
okD = np.logical_or.reduce([pc[rep>>k]<pc[e>>k] for k in cuts])
live = np.flatnonzero(okU&okD)
assert (okU.sum(),okD.sum(),len(live),w[live].sum())==(46415,46415,25966,43556)
U,D = np.zeros_like(ids),np.zeros_like(ids)
U[okU] = np.arange(1,1+okU.sum())
D[okD] = np.arange(1+okU.sum(),1+okU.sum()+okD.sum())
nv = int(D.max())

# It suffices to maximize over inclusion-maximal sides separately.
# At block endpoints k, the up partner has prefix count
# min(k,k-|A intersect [k]|+1). Every orbit conflicting with the
# up/left cone of A is dominated by this partner. Thus if A's cone is
# self-compatible and the partner is absent, that cone can be added.
# Reversal-complement gives the identical argument for D.
src,dst = [],[]
def arc(a,b):
    src.append(np.atleast_1d(a).astype(np.int32))
    dst.append(np.atleast_1d(b).astype(np.int32))
def imp(a,b):
    arc(a,b)
    arc(b^1,a^1)
arc(0,1)  # variable zero is false
for side,partner,boundary,dr in ((U,up,r<2,1),(D,down,l>0,-3)):
    i = ids[side!=0]
    x,y = 2*side[i],2*side[partner[i]]
    imp(x,y^1)
    imp(y^1,x)
    i = ids[(side!=0)&boundary]
    assert np.all(side[i+dr])
    imp(2*side[i],2*side[i+dr])
    for k in range(16):
        i = ids[(side!=0)&(((rep>>k)&3)==2)]
        j = pid(rep[i]^(3<<k))
        use = i!=j
        i,j = i[use],j[use]
        assert np.all(side[j])
        imp(2*side[i],2*side[j])

a,b = np.concatenate(src),np.concatenate(dst)
g = coo_matrix((np.ones(len(a),np.int32),(a,b)),shape=(2*nv+2,)*2).tocsr()
g.data[:] = 1
del src,dst,a,b
_,scc = connected_components(g,directed=True,connection="strong")
assert np.all(scc[::2]!=scc[1::2])
forced = np.zeros(g.shape[0],bool)
forced[breadth_first_order(g,1,return_predecessors=False)] = True
assert not np.any(forced[::2]&forced[1::2])
m = np.zeros(g.shape[0],np.int32)
pairs = {}
for v in range(nv+1):
    a = 2*v
    if forced[a] or forced[a^1]:
        code = int(forced[a])
    else:
        s,t = int(scc[a]),int(scc[a^1])
        key = (min(s,t),max(s,t))
        if key not in pairs: pairs[key] = 1+len(pairs)
        code = 2*pairs[key]+int(s>t)
    m[a],m[a^1] = code,code^1
M = len(pairs)
a,b = g.nonzero()
a,b = m[a],m[b]
keep = (a!=b)&(a!=0)&(b!=1)
a,b = a[keep],b[keep]
assert np.all(a>=2) and np.all(b>=2)
hard = np.unique(np.column_stack((a,b)),axis=0)
um,dm = m[2*U],m[2*D]
del g,a,b
ku,kd = pc[rep&255]>=5, pc[rep>>9]<=3
truth = np.full(2*M+2,-1,np.int8)
truth[:2] = [0,1]
for lits,vals in ((um,ku),(dm,kd)):
    truth[lits],truth[lits^1] = vals,~vals
assert np.array_equal(truth[um],ku) and np.array_equal(truth[dm],kd)
assert (truth>=0).all() and (truth[hard[:,0]]<=truth[hard[:,1]]).all()

const = 0
linear = Counter()
tables = defaultdict(lambda:[0]*4)
def unary(a,c):
    global const
    if a&1:
        const += c
        linear[a>>1] -= c
    else:
        linear[a>>1] += c
for i in live:
    a,b,c = int(um[i]),int(dm[i]),int(w[i])
    if not a or not b: continue
    if a==b==1: const += c
    elif a==1 or b==1: unary(max(a,b),c)
    elif a==b: unary(a,c)
    elif a!=(b^1):
        a,b = sorted((a,b))
        tables[a>>1,b>>1][2*(1-(a&1))+1-(b&1)] += c
qt = []
for (x,y),(g00,g01,g10,g11) in tables.items():
    const += g00
    linear[x] += g10-g00
    linear[y] += g01-g00
    c = g11-g01-g10+g00
    if c>0: qt.append((2*x,2*y,c))
    if c<0:
        linear[x] += c
        qt.append((2*x,2*y+1,-c))
ut = []
for x,c in linear.items():
    if c<0: const += c
    if c: ut.append((2*x+int(c<0),abs(c)))
bench = const+sum(c*int(truth[a]) for a,c in ut)+sum(c*int(truth[a])*int(truth[b]) for a,b,c in qt)
assert bench==P==w[ku&kd].sum()
print("maximal-side variables, hard implications, objective constant, unary and quadratic terms:",
      M,len(hard),const,len(ut),len(qt),flush=True)
print("forced-in and forced-out mass among initially live profiles:",
      w[live][(um[live]==1)&(dm[live]==1)].sum(),
      w[live][(um[live]==0)|(dm[live]==0)].sum(),flush=True)

# Branch-and-bound certificate: every consistent assignment cuts exactly
# twice its lost reward, whereas a relaxation need not label opposite
# literals oppositely. An integer feasible flow certifies a lower bound
# on that cut without having to trust the max-flow solver.
S,T = 1,0
base = const+sum(c for a,c in ut)+sum(c for a,b,c in qt)
inf = 4*(1+abs(base)+abs(const)+sum(c for a,c in ut)+sum(c for a,b,c in qt))
aa,bb = hard[:,0].tolist(),hard[:,1].tolist()
cc = [inf]*len(aa)
def soft(a,b,c):
    aa.extend((a,b^1)); bb.extend((b,a^1)); cc.extend((c,c))
for a,c in ut: soft(S,a,c)
for a,b,c in qt:
    soft(S,a,c)
    soft(a,b,c)
G = coo_matrix((np.array(cc,np.int64),(aa,bb)),shape=(2*M+2,)*2).tocsr()
del aa,bb,cc
def check_flow(cap,f):
    assert (f+f.T).nnz==0
    res = cap-f
    assert np.all(res.data>=0)
    net = np.asarray(f.sum(axis=1)).ravel()
    value = int(net[S])
    assert net[T]==-value and not np.any(net[2:])
    return value
proofdir = TemporaryDirectory()
def bound(fixed,name):
    fixed = set(map(int,fixed))-{S}
    if T in fixed or any((x^1) in fixed for x in fixed): return -1
    cap = G
    if fixed:
        z = np.array(sorted(fixed),np.int32)
        cap = G+coo_matrix((np.full(2*len(z),inf,np.int64),
                            (np.r_[np.full_like(z,S),z^1],np.r_[z,np.full_like(z,T)])),
                           shape=G.shape).tocsr()
    f = maximum_flow(cap,S,T).flow
    value = check_flow(cap,f)
    if value>=inf: upper = -1
    else: upper = base-(value+1)//2
    if upper<target:
        path = Path(proofdir.name)/(name+".npz")
        save_npz(path,f)
        assert check_flow(cap,load_npz(path))==value
    return upper
root = bound([],"root")
assert root>=P
print("root offset, certified integer upper bound, gap over product:",base,root,root-P,flush=True)

# For each side, partition by its first absent Katona outsider probe;
# '*' means all eight probes are present. This covers every assignment,
# without assuming that either side has a single quota.
ks = (8,6,10,4,12,2,14,16)
def reverse_complement(a): return int(f"{full^a:017b}"[::-1],2)
uprobe,dprobe = [],[]
for k in ks:
    a = (1<<(k//2))-1 | (full^((1<<k)-1))
    uprobe.append(int(um[pid(a)]))
    dprobe.append(int(dm[pid(reverse_complement(a))]))
def cases(probes):
    return [probes[:i]+[x^1] for i,x in enumerate(probes)]+[probes[:]]
uc,dc = cases(uprobe),cases(dprobe)
names = list(map(str,ks))+["*"]
single = {}
for i in range(len(uc)):
    if monotonic()-start>205: break
    single[i] = bound(uc[i],"u"+str(i))
    print("U case",names[i],"upper",single[i],flush=True)

# Reverse-complement interchanges U and D, so the unordered pairs suffice.
# Start with the cell in which neither side is contained in any probed K.
order = [8,0,1,2,3,4,5,6,7]
closed,unresolved,untested = 0,[],0
for h,i in enumerate(order):
    row = []
    for j in order[h:]:
        inherited = min(root,single.get(i,root),single.get(j,root))
        if inherited<target: z = inherited
        elif monotonic()-start>241:
            untested += 1
            row.append((names[j],None))
            continue
        else: z = min(inherited,bound(uc[i]+dc[j],f"c{i}_{j}"))
        row.append((names[j],z))
        if z<target: closed += 1
        else: unresolved.append((names[i],names[j],z))
    print("U case",names[i],"conditional D bounds (-1=infeasible):",row,flush=True)
print("unordered cells closed/unresolved/untested:",closed,len(unresolved),untested,
      "largest unresolved bound:",max((z for _,_,z in unresolved),default=None),
      "elapsed:",round(monotonic()-start,2),flush=True)
if not unresolved and not untested:
    print("All 45 cells have checked upper-bound certificates; maximum equals",P,flush=True)
else:
    print("No global exclusion; an upper bound reaching the target is not a witness.",flush=True)
```
