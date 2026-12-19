```python
import tempfile
from pathlib import Path
import importlib.util
import shutil
import time

work = Path(tempfile.mkdtemp(prefix="tree27-", dir=".")).resolve()
print("Private search directory:", work, flush=True)

source = r'''
import json
import math
import shutil
import time
from functools import lru_cache
from itertools import groupby
from pathlib import Path
import numpy as np

P = 998244353
QS = (3, 9)
N = 751065460
BINS = 128
U = np.uint64
inv = [[0] + [pow((1-pow(q,k,P)) % P, -1, P) for k in range(1,28)] for q in QS]
D = [math.prod((1-pow(q,k,P)) % P for k in range(1,28)) % P for q in QS]
assert all(D)

def parts(n, least=1):
    if not n:
        yield ()
    for k in range(least, min(13,n)+1):
        for rest in parts(n-k,k):
            yield (k,) + rest

H = [{}, {}]
codes = {}

@lru_cache(maxsize=12)
def forest(t):
    if not t:
        return np.empty((1,0), np.int32), (np.ones((1,1), U),)*2
    s = t[-1]
    old, pol = forest(t[:-1])
    start = old[:,-1] if len(t)>1 and t[-2]==s else np.zeros(len(old),np.int32)
    lengths = len(codes[s])-start
    parent = np.repeat(np.arange(len(old)), lengths)
    child = np.arange(len(parent)) - (np.cumsum(lengths)-lengths-start)[parent]
    ids = np.column_stack((old[parent],child)).astype(np.int32)
    out = []
    for h in range(2):
        a,b = pol[h][parent], H[h][s][child]
        c = np.zeros((len(ids),a.shape[1]+s), U)
        for k in range(s+1):
            c[:,k:k+a.shape[1]] += a*b[:,k:k+1]
        # At most 14 products per coefficient; 14*(P-1)^2 < 2^64.
        out.append(c % U(P))
    return ids, tuple(out)

for s in range(1,14):
    names, rows = [], [[],[]]
    for t in parts(s-1):
        ids, polys = forest(t)
        names.extend("("+"".join(codes[k][i] for k,i in zip(t,row))+")" for row in ids)
        for h,a in enumerate(polys):
            st = (a @ np.asarray(inv[h][1:s+1],dtype=U)) % U(P)
            rows[h].append(np.column_stack((st, (U(P)-a) % U(P))))
    codes[s] = names
    for h in range(2):
        H[h][s] = np.concatenate(rows[h])
    assert len(set(names)) == len(names)
assert [len(codes[s]) for s in range(1,14)] == [1,1,2,4,9,20,48,115,286,719,1842,4766,12486]

@lru_cache(None)
def ways(t):
    v = 1
    for s,g in groupby(t):
        m = sum(1 for _ in g)
        v *= math.comb(len(codes[s])+m-1,m)
    return v

profiles = tuple(parts(26))
counts = [ways(t) for t in profiles]
assert sum(counts) == N

def split(t):
    def score(i):
        a,b = ways(t[:i]),ways(t[i:])
        return max(0,max(a,b)-32768), a*b, max(a,b)
    return min(range(1,len(t)), key=score)

def mm(a,b):
    # No uint64 dot product accumulates more than 16 field products.
    v = (a[:,:16] @ b[:16]) % U(P)
    for k in range(16,a.shape[1],16):
        v = (v + (a[:,k:k+16] @ b[k:k+16]) % U(P)) % U(P)
    return v

def blocks(t):
    i = split(t)
    left,right = t[:i],t[i:]
    il,al = forest(left)
    ir,ar = forest(right)
    dl,dr = sum(left),sum(right)
    aa,bb = [],[]
    for h in range(2):
        m = np.asarray(inv[h],dtype=U)[1+np.arange(dl+1)[:,None]+np.arange(dr+1)]
        if dl >= dr:
            aa.append(mm(al[h],m))
            bb.append(ar[h])
        else:
            aa.append(al[h])
            bb.append(mm(ar[h],m.T))
    step = max(1,262144//len(ir))
    shared = left[-1] == right[0]
    for lo in range(0,len(il),step):
        li = il[lo:lo+step]
        j = int(np.searchsorted(ir[:,0],li[:,-1].min())) if shared else 0
        ri = ir[j:]
        key = (mm(aa[0][lo:lo+step],bb[0][j:].T) << U(30)) | mm(aa[1][lo:lo+step],bb[1][j:].T)
        valid = li[:,-1,None] <= ri[None,:,0] if shared else None
        # The profile and these two rows recover every individual tree.
        yield key,valid,li,ri

def scan(base, shard, nshards, seconds=185):
    deadline = time.monotonic()+seconds
    base = Path(base)
    folder = base/f"s{shard}-of-{nshards}"
    folder.mkdir(exist_ok=True)
    state = folder/"state.json"
    rec = json.loads(state.read_text()) if state.exists() else {"next":0,"runs":[],"selected":0}
    p0 = rec["next"]
    if p0 == len(profiles):
        return rec
    bounds = np.array([P*(shard*BINS+i)//(nshards*BINS) for i in range(BINS+1)],dtype=U) << U(30)
    buf = np.empty(1<<21,dtype=U)
    used,first = 0,p0

    def flush(last):
        nonlocal used,first
        if not used:
            return
        a = buf[:used]
        a.sort()
        ends = np.searchsorted(a,bounds).tolist()
        assert ends[0]==0 and ends[-1]==used
        if shutil.disk_usage(folder).free < a.nbytes + (64<<20):
            raise OSError("Insufficient free space for next sorted run")
        with (folder/f"r{len(rec['runs'])}.bin").open("xb") as f:
            a.tofile(f)
        rec["runs"].append([first,last,ends])
        rec["selected"] += used
        used,first = 0,last

    for j in range(p0,len(profiles)):
        total = 0
        for keys,valid,_,_ in blocks(profiles[j]):
            a = keys.ravel() if valid is None else keys[valid]
            total += len(a)
            if nshards != 1:
                a = a[(a>=bounds[0]) & (a<bounds[-1])]
            while len(a):
                n = min(len(a),len(buf)-used)
                buf[used:used+n] = a[:n]
                used += n
                a = a[n:]
                if used==len(buf):
                    flush(j)
        assert total == counts[j], (profiles[j],total,counts[j])
        if time.monotonic()>=deadline or j+1==len(profiles):
            flush(j)
            rec["next"] = j+1
            state.write_text(json.dumps(rec))
            break
    return rec

def reduce_bins(base,shard,nshards,rec,first=0,last=BINS,seconds=75):
    assert rec["next"] == len(profiles)
    folder = Path(base)/f"s{shard}-of-{nshards}"
    deadline = time.monotonic()+seconds
    seen,ties3,hits = 0,0,[]
    for b in range(first,last):
        n = sum(ends[b+1]-ends[b] for _,_,ends in rec["runs"])
        keys = np.empty(n,U)
        at = 0
        for r,(_,_,ends) in enumerate(rec["runs"]):
            k = ends[b+1]-ends[b]
            if k:
                data = np.fromfile(folder/f"r{r}.bin",dtype=U,count=k,offset=8*ends[b])
                assert len(data)==k
                keys[at:at+k] = data
                at += k
        assert at == n
        seen += n
        keys.sort()
        if n:
            q3 = keys >> U(30)
            cuts = np.flatnonzero(q3[1:]!=q3[:-1])+1
            sizes = np.diff(np.r_[0,cuts,n])
            ties3 += int(sizes @ (sizes-1))//2
            eq = keys[1:][keys[1:]==keys[:-1]]
            if len(eq):
                kk,nn = np.unique(eq,return_counts=True)
                hits.extend((int(k)>>30,int(k)%2**30,int(m)+1) for k,m in zip(kk,nn))
        if time.monotonic()>=deadline:
            break
    return {"bins":[first,b+1],"trees":seen,"q3_tied_pairs":ties3,"double_ties_r3_r9_multiplicity":hits}
'''
script = work/"search27.py"
script.write_text(source)
spec = importlib.util.spec_from_file_location("search27", script)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

print("D27 mod p at (3,9):", m.D, flush=True)
print("Centroid limb-size profiles:", len(m.profiles), "classes:", sum(m.counts), flush=True)
free = shutil.disk_usage(work).free
budget = max(1, min(free//3, free-(128<<20)))
shards = max(1, (8*m.N + budget-1)//budget)
print("Number of disjoint q=3 residue shards:", shards, flush=True)
start = time.monotonic()
rec = m.scan(work,0,shards)
print("Shard 0: profiles completed",rec["next"],"/",len(m.profiles),
      "classes enumerated",sum(m.counts[:rec["next"]]),"in shard",rec["selected"],
      "seconds",round(time.monotonic()-start,1),flush=True)
if rec["next"]==len(m.profiles):
    if shards==1:
        assert rec["selected"]==m.N
    result = m.reduce_bins(work,0,shards,rec,seconds=max(12,245-(time.monotonic()-start)))
    print("Exact pooled sieve:",result,flush=True)
    if result["bins"]==[0,m.BINS]:
        assert result["trees"]==rec["selected"]
```
