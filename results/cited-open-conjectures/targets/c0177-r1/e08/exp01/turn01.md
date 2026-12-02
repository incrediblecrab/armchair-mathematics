```python
from pathlib import Path
import tempfile, runpy

work = Path(tempfile.mkdtemp(prefix="petersen-a4-"))
runner = work / "census.py"
runner.write_text(r'''
from pathlib import Path
from itertools import permutations, combinations, compress
from functools import lru_cache
from collections import Counter
import hashlib, time
import numpy as np
from pysat.solvers import Minisat22

started = time.monotonic()
work = Path(__file__).parent
cert = work / "verified.bin"
S = list(permutations(range(4)))
A = [p for p in S if sum(p[i] > p[j] for i,j in combinations(range(4),2)) % 2 == 0]
assert len(A) == 12 and A[0] == (0,1,2,3)
def mul(p,q):
    return tuple(p[j] for j in q)
def inv(p):
    return tuple(p.index(i) for i in range(4))
prod = [[A.index(mul(p,q)) for q in A] for p in A]
conj = [[A.index(mul(mul(h,p),inv(h))) for p in A] for h in S]

@lru_cache(None)
def extend(group,p):
    if p in group:
        return group
    gens = group + (p,)
    seen, todo = {0}, [0]
    while todo:
        g = todo.pop()
        for h in gens:
            k = prod[g][h]
            if k not in seen:
                seen.add(k)
                todo.append(k)
    return tuple(sorted(seen))

@lru_cache(None)
def branches(stab):
    return [(p,tuple(h for h in stab if conj[h][p] == p))
            for p in range(12) if p == min(conj[h][p] for h in stab)]

def enumerate_reps(prefix,stab,group):
    if len(prefix) == 6:
        if len(group) == 12:
            assert len(stab) == 1
            yield prefix
        return
    for p,s in branches(stab):
        yield from enumerate_reps(prefix+(p,),s,extend(group,p))

T = np.array(list(enumerate_reps((),tuple(range(24)),(0,))),dtype=np.uint8)
assert len(T) == (12**6 - 4**6 - 4*(3**6-1))//24 == 124124
P = np.array(A,dtype=np.int16)
I = np.array([inv(p) for p in A],dtype=np.int16)
tree = [(0,1),(1,2),(2,3),(3,4)] + [(i,i+5) for i in range(5)]
chords = [(4,0),(5,7),(7,9),(9,6),(6,8),(8,5)]
slots, deg = [], [0]*10
for a,b in tree+chords:
    slots.append((a,b,deg[a],deg[b]))
    deg[a] += 1
    deg[b] += 1
assert deg == [3]*10 and len({tuple(sorted(e)) for e in tree+chords}) == 15

N = 40
bits = np.left_shift(np.uint64(1),np.arange(N,dtype=np.uint64))
full = np.uint64((1<<N)-1)
u,v = np.triu_indices(N,1)
pairs = list(zip(u.tolist(),v.tolist()))
exact = []
for x in range(N):
    vs = tuple(4*x+c+1 for c in range(4))
    exact.append(vs)
    exact.extend((-a,-b) for a,b in combinations(vs,2))
conflicts = [(-(4*x+c+1),-(4*y+c+1)) for c in range(4) for x,y in pairs]

def batch(ts,offset):
    n = len(ts)
    adj = np.empty((n,N,3),dtype=np.int16)
    for j,(a,b,sa,sb) in enumerate(slots):
        p = 0 if j < len(tree) else ts[:,j-len(tree)]
        adj[:,4*a:4*a+4,sa] = 4*b + P[p]
        adj[:,4*b:4*b+4,sb] = 4*a + I[p]

    # Parallel BFS from every vertex: ball[x] contains all endpoints
    # reachable from x in at most d edges after layer d.
    rows = np.arange(n)[:,None]
    ball = np.broadcast_to(bits,(n,N))
    layers, diam = [], np.zeros(n,dtype=np.uint8)
    for d in range(1,N):
        ball = (ball | ball[rows,adj[:,:,0]] | ball[rows,adj[:,:,1]]
                     | ball[rows,adj[:,:,2]])
        if d <= 3:
            layers.append(ball)
        complete = (ball == full).all(axis=1)
        diam[(diam == 0) & complete] = d
        if complete.all():
            break
    assert (diam > 0).all() and len(layers) == 3
    balls = [layers[0],layers[0],layers[1],layers[2]]
    masks = [(b[:,u] & bits[v]) != 0 for b in layers]
    use = np.concatenate([masks[0],masks[0],masks[1],masks[2]],axis=1)
    colors = np.empty((n,N),dtype=np.uint8)
    for i in range(n):
        cnf = exact + list(compress(conflicts,use[i].tobytes()))
        with Minisat22(bootstrap_with=cnf) as solver:
            if not solver.solve():
                t = ts[i].tolist()
                print("UNSAT candidate, zero-based index",offset+i,
                      "oriented permutations",list(zip(chords,[A[j] for j in t])),
                      "clauses",len(cnf),flush=True)
                (work/"candidate.txt").write_text(repr(t))
                return False
            pos = sorted(lit-1 for lit in solver.get_model() if lit > 0)
        assert len(pos) == N and all(k//4 == x for x,k in enumerate(pos))
        colors[i] = [k%4 for k in pos]

    # Check the models directly against closed BFS balls, without using clauses.
    for c,b in enumerate(balls):
        selected = colors == c
        members = np.bitwise_or.reduce(np.where(selected,bits,np.uint64(0)),axis=1)
        assert not np.any(selected & ((b & members[:,None]) != bits))
    records = np.column_stack((ts,colors,diam))
    assert records.dtype == np.uint8 and records.shape == (n,47)
    with cert.open("ab") as f:
        f.write(records.tobytes())
    return True

start = cert.stat().st_size//47 if cert.exists() else 0
assert not cert.exists() or cert.stat().st_size == 47*start
print("runner",__file__,"representatives",len(T),"resume index",start,flush=True)
hit = False
for i in range(start,len(T),256):
    if not batch(T[i:i+256],i):
        hit = True
        break
    if (i+256-start)%16384 == 0:
        print("checked through",min(i+256,len(T)),"elapsed",round(time.monotonic()-started,1),flush=True)
    if time.monotonic()-started > 245:
        break
if cert.exists():
    raw = cert.read_bytes()
    R = np.frombuffer(raw,dtype=np.uint8).reshape(-1,47)
    assert np.array_equal(R[:,:6],T[:len(R)])
    print("verified SAT",len(R),"of",len(T),"diameters",
          sorted(Counter(R[:,-1].tolist()).items()),"record SHA256",hashlib.sha256(raw).hexdigest())
    for i in sorted({0,int(R[:,-1].argmax())}):
        print("example index",i,"diameter",int(R[i,-1]),"chord images",
              [''.join(map(str,A[k])) for k in R[i,:6]],"witness",
              ' '.join(''.join("ABCD"[c] for c in R[i,j:j+4]) for j in range(6,46,4)))
    print("status","candidate" if hit else "complete" if len(R)==len(T) else "resume",
          "elapsed",round(time.monotonic()-started,1),flush=True)
''', encoding="ascii")
runpy.run_path(str(runner), run_name="__main__")
```
