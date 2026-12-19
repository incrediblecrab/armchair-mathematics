```python
from pathlib import Path
import itertools as it
import sys, shutil, time
import numpy as np

work = Path("/tmp/pinned_shell16_ukgx7oyd")
sys.path.insert(0, str(work))
from shell import U, I, load, loc, swap, TYPES

row, rt, cen, ct = map(load, ("row", "rowtype", "cen", "centype"))
edges = list(it.combinations(range(16), 2))
mm = np.lib.format.open_memmap
start = time.monotonic()

# For each row and each transposition, store the relative center for t*row.
# -1 means its distance from the root precludes selection (length two).
N = mm(work/"nbr.npy", mode="w+", dtype=np.int32, shape=(len(row), 120))
deg = np.zeros(len(cen), np.uint8)
hist = np.zeros((3, 5), np.int64)
for s in range(0, len(row), 8192):
    stop = min(s + 8192, len(row))
    x = row[s:stop]
    for e, (i,j) in enumerate(edges):
        v = loc(cen, swap(x,i,j))
        N[s:stop,e] = v
        ok = v >= 0
        # For a fixed t, left multiplication is injective.
        deg[v[ok]] += 1
        hist += np.bincount(5*rt[s:stop][ok].astype(np.int32) + ct[v[ok]],
                            minlength=15).reshape(3,5)
N.flush()
ptr = np.empty(len(cen)+1, np.int32)
ptr[0] = 0
np.cumsum(deg, dtype=np.int32, out=ptr[1:])
np.save(work/"ptr.npy", ptr)
inc = mm(work/"inc.npy", mode="w+", dtype=np.int32, shape=(int(ptr[-1]),))
cur = ptr[:-1].copy()
for e in range(120):
    v = N[:,e]
    r = np.flatnonzero(v >= 0).astype(np.int32)
    c = v[r]
    inc[cur[c]] = r
    cur[c] += 1
assert np.array_equal(cur,ptr[1:])
inc.flush()
print("per-center hits on rows (4),(3,2),(2,2,2), by center type:", flush=True)
for k,t in enumerate(TYPES[3:]):
    n = np.count_nonzero(ct == k)
    assert np.all(hist[:,k] % n == 0)
    h = hist[:,k] // n
    assert np.all(deg[ct==k] == h.sum())
    print(t, h.tolist(), flush=True)
del N, inc, cur, deg

# Per relative row, identify its matching edges and its oriented 3-cycle,
# by multiplying in S16 rather than using only the cycle-type totals.
E = np.full((len(row),3),-1,np.int16)
count = np.zeros(len(row),np.int8)
layerkey = row.copy()
for e,(i,j) in enumerate(edges):
    mask = (((row >> U(4*i)) & U(15)) == j) & (((row >> U(4*j)) & U(15)) == i)
    ix = np.flatnonzero(mask)
    E[ix,count[ix]] = e
    count[ix] += 1
    layerkey[ix] = swap(layerkey[ix],i,j)
assert np.all(count == np.choose(rt,[0,1,3]))
layer = np.full(len(row),-1,np.int16)
a,linv,lsize = np.unique(layerkey[rt==1],return_inverse=True,return_counts=True)
layer[rt==1] = linv
assert len(a)==1120 and np.all(lsize==78)
assert np.all(layerkey[rt==2]==I)
np.save(work/"layer.npy",layer)
np.save(work/"layerkey.npy",a)
np.save(work/"rowedge.npy",E)

pairs = [i*120+j for i,j in it.combinations(range(120),2)
         if not set(edges[i]).intersection(edges[j])]
pair_lookup = np.full(120*120,-1,np.int16)
pair_lookup[pairs] = np.arange(len(pairs),dtype=np.int16)
P = np.full((len(row),3),-1,np.int16)
ix = np.flatnonzero(rt==2)
for k,(i,j) in enumerate(it.combinations(range(3),2)):
    P[ix,k] = pair_lookup[E[ix,i]*120+E[ix,j]]
assert np.all(P[ix]>=0)
np.save(work/"rowpair.npy",P)
np.save(work/"paircode.npy",np.array(pairs,dtype=np.int16))
print("j, cut count per root, triple rows per cut, required residual modulus:")
for j,codes,mod in [(0,np.zeros(len(ix),np.int8),4),(1,E[ix].ravel(),3),(2,P[ix].ravel(),2)]:
    mult = np.bincount(codes)
    assert mult.min()==mult.max()
    print(j,len(mult),int(mult[0]),mod,flush=True)

for b in range(2):
    sh = load(f"censhare{b}")
    a0,a1 = load(f"allow{b}0"),load(f"allow{b}1")
    h = np.flatnonzero(sh>=0)
    assert np.array_equal(a1[h],a0[sh[h]])
    preboth = h[(ct[h]<4)&(ct[sh[h]]<4)&a1[h]]
    cross = h[((ct[h]==4)^(ct[sh[h]]==4))&a1[h]]
    npre = int(np.count_nonzero((ct<4)&a0)+np.count_nonzero((ct<4)&a1)-len(preboth))
    print("branch",b,"distinct eligible pre-four-matching variables",npre,
          "shared pre/pre",len(preboth),"shared pre/four-matching",len(cross),flush=True)
print("compiler",shutil.which("g++") or shutil.which("clang++"),
      "index construction seconds",round(time.monotonic()-start,1),flush=True)
```
