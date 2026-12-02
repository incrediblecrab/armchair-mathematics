```python
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import numpy as np

L, Q, G = 58, 9, 9**4
V = range(1, 16)
bits = [tuple(v >> j & 1 for j in range(4)) for v in V]
axes = (1, 2, 3, 4)
samples = [
    (5,2,2,8,8,7,6,5,8,0,6,1,0,0,0),
    (8,8,2,8,2,1,3,8,6,6,0,6,0,0,0),
    (8,2,8,8,6,3,3,8,6,3,3,0,0,0,0),
]
for m in samples:
    # Every layer counts at most 2^58 indexed subsequences, so uint64 is exact.
    D = np.zeros((37,9,9,9,9), np.uint64)
    D[(0,)*5] = 1
    for v,c in enumerate(m):
        for _ in range(c):
            D[1:] += np.roll(D[:-1], bits[v], axis=axes)
    print("Previously unresolved weight-58 sample, exact N36:", m,
          int(D[36,0,0,0,0]), flush=True)
del D

P = 3**np.arange(15, dtype=np.int64)
K = int(P[7])
n = 3**15
wt = np.zeros(1, np.uint8)
grp = np.zeros(1, np.uint16)
places = np.array([729,81,9,1])
gcoord = np.arange(G)[:,None] // places % 9
for v in range(15):
    sh = (((gcoord + bits[v]) % 9) @ places).astype(np.uint16)
    u = sh[grp]
    grp = np.concatenate((grp,u,sh[u]))
    wt = np.concatenate((wt,wt+1,wt+2))
key = wt.astype(np.int32)*G + grp
del grp

def sums(ids):
    C = np.zeros((4,len(ids)), np.int16)
    for i,p in enumerate(P):
        d = (ids//p%3).astype(np.int16)
        for j in range(4):
            if bits[i][j]:
                C[j] += d
    return C

def close(T):
    for p in P:
        x = T.reshape(-1,3,p)
        x[:,1] |= x[:,0]
        x[:,2] |= x[:,1]

def perm_table(dst,i,j,base):
    k = np.arange(3**(j-i))
    return sum(k//P[h-i]%3 * base**dst[h] for h in range(i,j))

sym = []
for pi in permutations(range(4)):
    dst = [sum((v>>j&1)<<pi[j] for j in range(4))-1 for v in V]
    sym.append((perm_table(dst,0,7,3),perm_table(dst,7,15,3)))

ids = np.flatnonzero(wt==12)
pure = np.zeros(n,bool)
pure[ids[np.all(sums(ids)%3==0,axis=0)]] = 1
close(pure)
A,B,W = {},{},{}
for s in (16,15,14):
    ids = np.flatnonzero((wt==s)&~pure)
    lo,hi = ids%K,ids//K
    keep = np.ones(len(ids),bool)
    fixed = np.zeros(len(ids),np.int8)
    for u,v in sym:
        im = u[lo]+v[hi]
        keep &= ids<=im
        fixed += ids==im
    A[s],W[s] = ids[keep],24//fixed[keep]
    B[s] = np.flatnonzero(wt==L-3*s)
del pure,ids,lo,hi,keep,fixed,im

# For a fine capacity b, these tables enumerate every z<=b, without
# enumerating indexed choices that have the same multiplicities.
def subtable(k,scale):
    a = [np.zeros(1,np.int32)]
    for i in range(k):
        p = int(P[i])*scale
        a = (a + [np.concatenate((x,x+p)) for x in a] +
             [np.concatenate((x,x+p,x+2*p)) for x in a])
    return a
sublo,subhi = subtable(7,1),subtable(8,K)
short = np.flatnonzero((wt>=1)&(wt<=3))
short = short[np.argsort(wt[short],kind="stable")]

def exact_holes(a,s,bs):
    # For any fine subvector z of size r, select z and omit
    # 3s-36+r terms from the coarse sequence 3a. Those omitted
    # terms must sum to sum(3a)+sum(z) mod 9. This tests ALL x<=m:
    # no digitwise non-borrowing assumption remains.
    cap = 3*(a//P%3)
    start = tuple((-cap@np.array(bits)) % 9)
    D = np.zeros((L-36+1,9,9,9,9),bool)
    D[(0,)+start] = 1
    for i,c in enumerate(cap):
        for step in (1,2,4):
            r = min(int(c),step)
            if not r:
                break
            c -= r
            D[r:] |= np.roll(D[:-r],tuple(r*b for b in bits[i]),axis=axes)
    good = np.zeros(31*G,bool)
    F = D[3*s-36:].ravel()
    good[:len(F)] = F
    if good[0]:
        return bs[:0]
    if len(bs)>200:
        for z in short[good[key[short]]][:96]:
            d = z//P%3
            has = np.ones(len(bs),bool)
            for i in np.flatnonzero(d):
                has &= bs//P[i]%3 >= d[i]
            bs = bs[~has]
            if len(bs)<=200:
                break
    if len(bs)>1400:
        allgood = good[key]
        close(allgood)
        return bs[~allgood[bs]]
    out = []
    for b in bs:
        sub = sublo[b%K][:,None] + subhi[b//K]
        if not np.any(good[key[sub]]):
            out.append(b)
    return np.asarray(out,dtype=np.int64)

ts = (7,8,9,10)  # With |b|<=16, other mixed splits are impossible:
                 # t=11 would require three identical fine terms, but b_v<=2.
old = {14:3630,15:902880,16:170509356}
bad_records = []
bad_total = 0
with TemporaryDirectory() as td:
    for t in ts:
        for fine,targets in ((0,A),(1,B)):
            ids = np.flatnonzero(wt==(36-3*t if fine else t))
            C = sums(ids)
            if fine:
                ok = np.all(C%3==0,axis=0)
                ids,C = ids[ok],-(C[:,ok]//3)
            sig = ((C%3).T@np.array([1,3,9,27],np.int16)).astype(np.uint8)
            for word in (0,1):
                take = sig//64==word
                T = np.zeros(n,np.uint64)
                T[ids[take]] = np.uint64(1)<<(sig[take]%64).astype(np.uint64)
                close(T)
                for s,sel in targets.items():
                    if 36-3*t<=L-3*s:
                        np.save(Path(td)/f"{s}_{t}_{fine}_{word}",T[sel])
                del T
    for s in A:
        nb = len(B[s])
        full = (1<<nb)-1
        sigs = []
        for t in ts:
            if 36-3*t>L-3*s:
                continue
            for w in (0,1):
                U,Z = [np.load(Path(td)/f"{s}_{t}_{f}_{w}.npy") for f in (0,1)]
                common = int(np.bitwise_or.reduce(U)&np.bitwise_or.reduce(Z))
                while common:
                    bit = common & -common
                    common -= bit
                    p = int.from_bytes(np.packbits((Z&np.uint64(bit))!=0,
                                           bitorder="little").tobytes(),"little")
                    sigs.append((p.bit_count(),full^p,(U&np.uint64(bit))!=0))
        sigs.sort(key=lambda e:e[0])
        if sigs:
            packed = np.packbits(np.column_stack([e[2] for e in sigs]),
                                 axis=1,bitorder="little")
            rows = [int.from_bytes(x.tobytes(),"little") for x in packed]
        else:
            rows = [0]*len(A[s])
        neg = [e[1] for e in sigs]
        del sigs
        keys = sorted(set(rows))
        size = 1<<(len(keys)-1).bit_length()
        tree = [0]*size+keys+[keys[-1]]*(size-len(keys))
        for i in range(size-1,0,-1):
            tree[i] = tree[2*i]&tree[2*i+1]
        stack = [(1,full,0)]
        surviving = {}
        while stack:
            i,active,prev = stack.pop()
            m = tree[i]
            extra = m^prev
            while active and extra:
                j = extra.bit_length()-1
                active &= neg[j]
                extra ^= 1<<j
            if not active:
                continue
            if i>=size:
                if i-size<len(keys):
                    buf = np.frombuffer(active.to_bytes((nb+7)//8,"little"),np.uint8)
                    surviving[m] = B[s][np.unpackbits(buf,bitorder="little",
                                                      count=nb).astype(bool)]
            else:
                stack.extend(((2*i,active,m),(2*i+1,active,m)))
        del neg,tree
        before = after = 0
        for i,k in enumerate(rows):
            if k not in surviving:
                continue
            bs = surviving[k]
            w,a = int(W[s][i]),int(A[s][i])
            before += w*len(bs)
            holes = exact_holes(a,s,bs)
            if len(holes):
                if not after:
                    print("First exact weight-58 hole for coarse weight",s,
                          tuple(map(int,3*(a//P%3)+holes[0]//P%3)),flush=True)
                after += w*len(holes)
                if bad_total+after<=150000:
                    bad_records.append((a,holes))
        assert before==old[s],(s,before,old[s])
        bad_total += after
        print("Coarse weight, previous residual, exact residual:",s,before,after,flush=True)

print("Exact weight-58 failures out of 7974757067895:",bad_total,flush=True)
if not bad_total:
    print("All q=9d, d a power of 3, excluded: floor(m/d) has cap 8 and",
          "weight at least ceil(57+11/d)>=58. Multiply a 36-witness by d.")
elif bad_total<=150000:
    # Above weight 36 a vector is bad iff ALL its immediate predecessors
    # are bad: every 36-witness leaves at least one unused indexed term.
    cv,ch = perm_table(list(range(15)),0,7,9),perm_table(list(range(15)),7,15,9)
    def base9(z):
        return cv[z%K]+ch[z//K]
    badset = set()
    for a,bs in bad_records:
        for u,v in sym:
            aa,bb = u[a%K]+v[a//K],u[bs%K]+v[bs//K]
            badset.update(map(int,3*base9(aa)+base9(bb)))
    assert len(badset)==bad_total
    p9 = [9**i for i in range(15)]
    for length in range(59,69):
        up = set()
        for c in badset:
            last = max(i for i,p in enumerate(p9) if c//p%9)
            for i in range(last,15):
                if c//p9[i]%9==8:
                    continue
                b = c+p9[i]
                if all(b-p in badset for p in p9 if b//p%9):
                    up.add(b)
        print("Weight, exact number without 36-witness:",length,len(up),flush=True)
        badset = up
        if not up:
            break
```
