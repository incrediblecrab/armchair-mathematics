```python
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

start = monotonic()
deadline = start + 255
base = Path("slack9-proof-vqflrfno/depth1.npz")
old = np.load(base, allow_pickle=False) if base.is_file() else None
out = Path(mkdtemp(prefix="slack9-covers-", dir=".")).resolve()
D = 1 << 20

groups = [(x,k-x) for k in range(4) for x in range(k+1)]
pref = np.array([[(t & ((1<<d)-1)).bit_count() for t in range(512)]
                 for d in range(10)], dtype=np.int16)
H = np.maximum.reduce([a[:,None]+a[None,:]-d for d,a in enumerate(pref)])
K = H + 9 - pref[9,:,None] - pref[9,None,:]
raw = [(g,t) for g,(x,y) in enumerate(groups) for t in range(512)
       if H[t,t] >= 2*x and K[t,t] >= 2*y]
g,t = np.array(raw).T
x,y = np.array(groups)[g].T
ok = (H[np.ix_(t,t)] >= x[:,None]+x) & (K[np.ix_(t,t)] >= y[:,None]+y)
assert len(raw) == 1388 and ok.diagonal().all()
# Equal CLOSED compatibility rows are mutually compatible true twins.
key = {}
mod = []
reps = []
for i,b in enumerate(np.packbits(ok,axis=1,bitorder="little")):
    k = b.tobytes()
    if k not in key:
        key[k] = len(reps)
        reps.append(i)
    mod.append(key[k])
mod = np.array(mod)
N = len(reps)
conf = ~ok[np.ix_(reps,reps)]
assert np.array_equal(~conf[np.ix_(mod,mod)],ok)
features = np.zeros((N,10),dtype=np.int64)
np.add.at(features,(mod,g),1)
deg = conf.sum(axis=1)
np.savez_compressed(out/"vertices.npz",groups=groups,raw=raw,mod=mod,reps=reps)
print("raw types / closed-neighborhood classes:", len(raw), N, flush=True)

def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def benchmark(p,q):
    def A(t,i):
        return sum(comb(t+2*i,j) for j in range(i+1))
    return 2*max(A(p,i)*A(q,4-i) for i in range(5))

branchmask = []
if old is not None:
    rawid = {v:i for i,v in enumerate(raw)}
    first = [rawid[(int(gg)+1,int(tt))] for gg,tt in old["types"][old["order"]]]
    later = np.ones(len(raw),dtype=bool)
    for v in first:
        a = np.zeros(N,dtype=bool)
        a[mod[later & ok[v]]] = True
        branchmask.append(bits(a))
        later[v] = False
    fg = g[first]
    cases = [tuple(map(int,pq)) for pq in old["pairs"][old["opens"]>0]]
    oldrows, oldz = old["rows"], old["zeros"]
else:
    # Superset of the unfinished cases using the printed depth-one ranges.
    cases = [(p,q) for p in range(2,8) for q in range(p,17)
             if 512+260*(p+q)+92*comb(p+q,2)+20*comb(p+q,3)>benchmark(p,q)]
cases.sort(key=lambda v:(sum(v),v))
rng = np.random.default_rng(90731)
pool = {}

def add_cuts(vals, orders):
    before = len(pool)
    for perm in orders:
        masks = [bits(row) for row in conf[np.ix_(perm,perm)]]
        val = vals[perm]
        pos = bits(val > 1e-8)
        for i in range(N):
            if val[i] <= 1e-8:
                continue
            c = masks[i] & pos
            ids = [int(perm[i])]
            mass = val[i]
            while c:
                j = (c & -c).bit_length()-1
                ids.append(int(perm[j]))
                mass += val[j]
                c &= masks[j]
            if mass > 1.0000001 and len(ids)>1:
                pool[tuple(sorted(ids))] = None
    return len(pool)-before

ones = np.ones(N)
add_cuts(ones,[np.argsort(-deg,kind="stable"),rng.permutation(N),rng.permutation(N)])
print("initial conflict cliques:",len(pool), "parameter cases:",len(cases),flush=True)

def cover(rows, dual, weight):
    load = np.zeros(N,dtype=np.int64)
    cert = []
    for j in np.flatnonzero(dual > 0):
        mult = int(round(D*dual[j]))
        if mult <= 0:
            continue
        row = rows[j]
        ix = np.array(row)
        assert np.all(conf[np.ix_(ix,ix)] | np.eye(len(ix),dtype=bool))
        load[ix] += mult
        cert.append((mult,row))
    for i in np.flatnonzero(load < D*weight):
        deficit = int(D*weight[i]-load[i])
        cert.append((deficit,(int(i),)))
        load[i] += deficit
    assert np.all(load >= D*weight)
    return cert

def check_witness(vals,p,q,M):
    chosen = np.flatnonzero(vals > 0.9999999)
    if conf[np.ix_(chosen,chosen)].any():
        return
    chosen_raw = np.flatnonzero(np.isin(mod,chosen) & (x<=p) & (y<=q))
    weight = sum(comb(p,int(x[i]))*comb(q,int(y[i])) for i in chosen_raw)
    if weight <= M:
        return
    obj = [(int(x[i]),int(t[i]),int(y[i])) for i in chosen_raw]
    for i,(a,T,b) in enumerate(obj):
        for A,U,B in obj[:i+1]:
            assert any((T & ((1<<d)-1)).bit_count()+(U & ((1<<d)-1)).bit_count()-d
                       >= max(a+A,T.bit_count()+U.bit_count()-9+b+B) for d in range(10))
    print("VERIFIED WITNESS p,q,n,weight,M,(x,trace_mask,y):",
          p,q,p+q+9,weight,M,obj,flush=True)
    raise SystemExit

records = []
for p,q in cases:
    if monotonic() >= deadline:
        break
    M = benchmark(p,q)
    w = np.array([comb(p,a)*comb(q,b) for a,b in groups],dtype=np.int64)
    weight = features @ w
    feasible = bits(weight > 0)
    if old is not None:
        oldub = oldz + oldrows @ w[1:]
        opens = [int(j) for j in np.flatnonzero((oldub>M) & (w[fg]>0))]
    else:
        opens = [-1]
    original = len(opens)
    best = int(sum(weight))
    proofs = []
    for rnd in range(11):
        if monotonic() >= deadline:
            break
        rows = list(pool)
        lengths = np.array([len(row) for row in rows],dtype=int)
        ix = np.fromiter((i for row in rows for i in row),dtype=np.int32,count=int(lengths.sum()))
        mat = csr_matrix((np.ones(len(ix)),ix,np.r_[0,np.cumsum(lengths)]),
                         shape=(len(rows),N))
        res = linprog(-weight,A_ub=mat,b_ub=np.ones(len(rows)),bounds=(0,1),
                      method="highs-ds",options={"time_limit":max(0.1,min(15,deadline-monotonic()))})
        if not res.success:
            print("LP stopped, no pruning from this solve:",p,q,res.status,flush=True)
            break
        check_witness(res.x,p,q,M)
        dual = -res.ineqlin.marginals
        cert = cover(rows,dual,weight)
        ub = sum(a for a,r in cert)//D
        cm = [(a,sum(1<<i for i in r)) for a,r in cert]
        if ub<=M:
            remaining = []
        elif old is not None:
            remaining = [j for j in opens if sum(a for a,c in cm
                         if c & feasible & branchmask[j])//D > M]
        else:
            remaining = opens
        if ub < best or len(remaining)<len(opens) or not proofs:
            proofs.append({"root_upper":ub,"terms":cert})
        best = min(best,ub)
        opens = remaining
        if not opens:
            break
        if len(pool)>19000:
            pool = dict.fromkeys(row for row,z in zip(rows,dual) if z>1e-9)
        vals = res.x
        orders = [np.lexsort((rng.random(N),-vals)),
                  np.lexsort((rng.random(N),-deg,-vals)),
                  np.lexsort((rng.random(N),-weight,-vals))]
        if not add_cuts(vals,orders):
            break
    rec = dict(p=p,q=q,M=M,root_upper=best,initial_branches=original,
               unfinished=opens,scale=D,covers=proofs)
    (out/f"{p}-{q}.json").write_text(json.dumps(rec,separators=(",",":")))
    records.append((p,q,M,best,original,len(opens)))
    print("p,q,M,rootUB,branches before/after:",*records[-1],flush=True)

(out/"summary.json").write_text(json.dumps(records))
print("closed pairs / processed / queued:",sum(r[-1]==0 for r in records),
      len(records),len(cases),"remaining branches among processed:",sum(r[-1] for r in records),
      "exact cover archive:",out,flush=True)
```
