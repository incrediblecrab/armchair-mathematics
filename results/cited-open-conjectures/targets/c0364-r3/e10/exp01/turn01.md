```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="hive7q4-", dir=".")).resolve()
print("Workspace:", work, flush=True)
source = r'''
import gzip, itertools, pickle, sys, time
from pathlib import Path
from functools import lru_cache
import numpy as np

work = Path(__file__).resolve().parent
P = 65521
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
points = [(x,y) for x in range(8) for y in range(8-x)]
inside = [p for p in points if min(*p,7-sum(p)) > 0]
def add(p,d):
    return p[0]+d[0], p[1]+d[1]
def edge(p,q):
    return tuple(sorted((p,q)))
rows = {}
for p in points:
    for i in range(3):
        q = add(p,D[i])
        u,v = add(p,D[(i-1)%6]), add(p,D[(i+1)%6])
        if all(z in points for z in (q,u,v)):
            rows[edge(p,q)] = [int(z==p)+int(z==q)-int(z==u)-int(z==v) for z in inside]
edges = sorted(rows)
R = np.array([rows[e] for e in edges], dtype=np.int8)
hexes = [tuple(edges.index(edge(p,add(p,d))) for d in D) for p in inside]
assert R.shape == (63,15)
# Check the balance on the full heights, including the boundary.
F = np.zeros((63,len(points)),dtype=int)
for j,(p,q) in enumerate(edges):
    F[j,points.index(p)] = F[j,points.index(q)] = 1
    common = set(add(p,d) for d in D) & set(add(q,d) for d in D)
    assert len(common)==2
    for z in common: F[j,points.index(z)] = -1
assert np.array_equal(R,F[:,[points.index(p) for p in inside]])
for a,b,c,d,e,f in hexes:
    assert np.array_equal(F[a]-F[d],F[c]-F[f])
    assert np.array_equal(F[a]-F[d],F[e]-F[b])

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
V = np.arange(1<<15)
X = ((V[:,None] >> np.arange(15)) & 1).astype(np.int8)
Y = X @ R.T
Yt = np.ascontiguousarray(Y.T)
ALL = (1<<63)-1
nonzero = (1<<(1<<15))-2
binary_ker = [pack(col==0) for col in Yt]
def indices(t):
    while t:
        k=t&-t
        yield k.bit_length()-1
        t-=k

rank_witness = {}
full_masks = set()
rlist = R.astype(int).tolist()
@lru_cache(maxsize=4096)
def inv(a):
    return pow(a,-1,P)

def full(t):
    if t in full_masks: return True
    if t in rank_witness: return False
    cand = nonzero
    for j in indices(t):
        cand &= binary_ker[j]
        if not cand: break
    if cand:
        z = (cand&-cand).bit_length()-1
        rank_witness[t] = z
        return False
    piv = {}
    for j in indices(t):
        w = rlist[j].copy()
        for i in range(15):
            c = w[i] % P
            if not c: continue
            if i not in piv:
                k = inv(c)
                piv[i] = [0]*i+[v*k%P for v in w[i:]]
                break
            u = piv[i]
            for k in range(i+1,15):
                w[k] -= c*u[k]
        if len(piv)==15:
            full_masks.add(t)
            return True
    z = [0]*15
    z[next(i for i in range(15) if i not in piv)] = 1
    for i in sorted(piv,reverse=True):
        z[i] = -sum(a*b for a,b in zip(piv[i][i+1:],z[i+1:]))%P
    assert any(z) and all(sum(a*b for a,b in zip(rlist[j],z))%P==0 for j in indices(t))
    rank_witness[t] = tuple(z)
    return False

# For each hex and residue of the common difference, tabulate maximal
# possibly-tight subsets for the three possible signs of that difference.
tables = []
for h in hexes:
    table = {}
    for w in range(64):
        def emb(bits):
            return sum(1<<h[i] for i in range(6) if bits>>i&1)
        for nonzero_diff in (False,True):
            opts = {w&0b010101,w&0b101010}
            if not nonzero_diff:
                opts.add(w & ((w>>3)|((w&7)<<3)))
            opts = sorted(v for v in opts if not any(v!=u and v&u==v for u in opts))
            table[emb(w),nonzero_diff] = tuple(emb(w^v) for v in opts)
    tables.append((sum(1<<j for j in h),table))

def close(t0,slack,q):
    # Every actual tight set follows at least one branch. A terminal
    # full-rank superset is only a candidate, not an asserted vertex.
    descr = [(mask,tab,bool((int(slack[h[0]])-int(slack[h[3]]))%q))
             for h,(mask,tab) in zip(hexes,tables)]
    todo=[t0]; seen=set(); leaves=set()
    while todo:
        t=todo.pop()
        if t in seen: continue
        seen.add(t)
        if not full(t): continue
        best=None; score=None
        for mask,tab,diff in descr:
            opts=tab[t&mask,diff]
            if opts==(0,): continue
            s=(len(opts),-min(x.bit_count() for x in opts),-sum(x.bit_count() for x in opts))
            if best is None or s<score:
                best,score=opts,s
        if best is None: leaves.add(t)
        else: todo.extend(t^rm for rm in best)
    return tuple(sorted(t for t in leaves if not any(t!=u and t&u==t for u in leaves)))

perms = []
for s in itertools.permutations(range(3)):
    perm=[]
    for p in inside:
        v=(*p,7-sum(p))
        perm.append(inside.index((v[s[0]],v[s[1]])))
    perms.append(perm)
images = np.stack([X @ (1<<np.array(perm)) for perm in perms])
reps = np.flatnonzero(images.min(axis=0)==V)[1:].tolist()
assert sum(len(set(images[:,a])) for a in reps)==32767

def run(budget=230):
    start=time.monotonic()
    path=work/"parity.pkl.gz"
    if path.exists():
        with gzip.open(path,"rb") as f: done,root_ok,candidates,old=pickle.load(f)
        rank_witness.update(old)
    else:
        done=0; root_ok=0; candidates={}
    for a in reps[done:]:
        ell=Y[a]%2
        t=pack(ell==0)
        if full(t):
            root_ok+=1
            L=close(t,ell,2)
            if L: candidates[a]=L
        done+=1
        if time.monotonic()-start>budget: break
    with gzip.open(path,"wb",compresslevel=2) as f:
        pickle.dump((done,root_ok,candidates,rank_witness),f,protocol=5)
    print("parity reps done/total:",done,len(reps),
          "initial rank 15:",root_ok,"after balance:",len(candidates),
          "maximal candidate masks:",sum(map(len,candidates.values())))
    from collections import Counter
    print("candidate mask size histogram:",sorted(Counter(
        t.bit_count() for L in candidates.values() for t in L).items()))
    print("saved deficient-mask witnesses:",len(rank_witness),
          "seconds:",round(time.monotonic()-start,2),flush=True)

if __name__=="__main__": run()
'''
script = work / "screen.py"
script.write_text(source)
exec(compile(source, str(script), "exec"), {"__name__":"__main__", "__file__":str(script)})
```
