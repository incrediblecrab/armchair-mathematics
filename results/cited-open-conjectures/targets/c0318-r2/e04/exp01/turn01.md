```python
from pathlib import Path
import tempfile

root = Path(tempfile.mkdtemp(prefix="kalai14-", dir=".")).resolve()
source = r'''
from functools import cache
from collections import defaultdict, Counter
from itertools import chain
from pathlib import Path
import hashlib
import numpy as np

ROOT = Path(__file__).resolve().parent
N, K, E = 14, 58786, (1 << 14) - 1
chords = [tuple(sorted((i, (i+d) % N)))
          for d in range(2, 8) for i in range(7 if d == 7 else 14)]
ci = {e:i for i,e in enumerate(chords)}
assert len(ci) == 77
cb = {e:1 << i for e,i in ci.items()}

@cache
def triang(a,b):
    if b-a <= 2:
        return (0,)
    return tuple(x | y | cb.get((a,k),0) | cb.get((k,b),0)
                 for k in range(a+1,b)
                 for x in triang(a,k) for y in triang(k,b))

L70 = (1 << 70)-1
LANES = sum(1 << (14*k) for k in range(5))
def rot(x,k):
    k %= 14
    if not k:
        return x
    a, d = x & L70, x >> 70
    wrap = LANES * ((1 << k)-1)
    j = k % 7
    return ((((a << k) & L70) & ~wrap) | ((a >> (14-k)) & wrap)
            | ((((d << j) | (d >> (7-j))) & 127) << 70))

def bits(x):
    while x:
        a = x & -x
        yield a.bit_length()-1
        x ^= a

rf = [cb[tuple(sorted(((-a)%14,(-b)%14)))] for a,b in chords]
def reflect(x):
    return sum(rf[i] for i in bits(x))

def enumerate14():
    T = sorted(triang(0,13))
    triang.cache_clear()
    idx = {x:i for i,x in enumerate(T)}
    assert len(T) == len(idx) == 208012 and all(x.bit_count()==11 for x in T)
    assert sum(bool(x&1) for x in T)==K
    for i,(a,b) in enumerate(chords):
        assert rot(1<<i,1) == cb[tuple(sorted(((a+1)%14,(b+1)%14)))]
    rid = np.empty((len(T),14),np.int32)
    period = np.zeros(len(T),np.uint8)
    rot_reps, dih = [], []
    for i,x in enumerate(T):
        if period[i]:
            continue
        row = [idx[rot(x,k)] for k in range(14)]
        p = len(set(row))
        assert p in (7,14)
        rot_reps.append(i)
        for k,j in enumerate(row[:p]):
            rid[j] = row[k:]+row[:k]
            period[j] = p
        f = reflect(x)
        images = sorted(set(row) | {idx[rot(f,k)] for k in range(14)})
        if images[0] == i:
            dih.append(images)
    assert sum(map(len,dih)) == len(T)
    return T, rid, period, rot_reps, dih

def wordsets(words):
    w = np.frombuffer(b''.join(x.to_bytes(16,'little') for x in words),
                      dtype='<u8').reshape(-1,2)
    return [int.from_bytes(np.packbits(((w[:,j//64] >> (j%64)) & 1)
                           .astype(np.uint8),bitorder='little').tobytes(),'little')
            for j in range(77)]

def nhit(x,sets):
    u = 0
    for j in bits(x):
        u |= sets[j]
    return u.bit_count()

def er(x,k):
    return ((x<<k) | (x>>(14-k))) & E
canonical = [min((er(x,k),k) for k in range(14)) for x in range(E+1)]
holes = sorted({h for h,r in canonical if h != 0})

def viable(h,p):
    if not h:
        return True
    # Short-orbit bins use only half-turn invariant triangulations.
    if p == 7:
        s = h & 127
        if s.bit_count() == 1:
            return True
        return True
    return h.bit_count() >= 4 or (
        h.bit_count() >= 2 and not (h & er(h,1)))

@cache
def options(s,p):
    opts = []
    for h in holes:
        if h == E or (p == 7 and er(h,7) != h):
            continue
        for k in range(p):
            a = er(s,k)
            if a & ~h:
                continue
            left = h ^ a
            if viable(left,p):
                # Prefer exact closure, then the smallest fillable remainder.
                opts.append((left.bit_count(), (left & er(left,1)).bit_count(),
                             h,k))
    return [(h,k) for _,__,h,k in sorted(opts)]

def initial_packing(T,rid,period,rot_reps):
    batches = []
    for p in (7,14):
        order = [i for i in rot_reps if period[i]==p]
        order.sort(key=lambda i:(-(T[i]&E).bit_count(),i))
        rooms = defaultdict(list)
        for i in order:
            s,k0 = canonical[T[i]&E]
            i = int(rid[i,k0])
            aligned = rid[i]
            used = None
            for h,k in options(s,p):
                bucket = rooms.get(h)
                if not bucket:
                    continue
                j = int(aligned[k])
                x = T[j]
                for pos in range(len(bucket)-1,-1,-1):
                    occ,members = bucket[pos]
                    if not (x & occ):
                        used = (h,j,occ,members)
                        bucket[pos] = bucket[-1]
                        bucket.pop()
                        break
                if used is not None:
                    break
            if used is None:
                h,j,occ,members = E,i,0,[]
            else:
                h,j,occ,members = used
            members.append(j)
            occ |= T[j]
            h2,k2 = canonical[h ^ (T[j]&E)]
            if h2:
                rooms[h2].append((rot(occ,k2),
                                  [int(rid[v,k2]) for v in members]))
            else:
                batches.append((p,members))
        batches.extend((p,m) for bucket in rooms.values() for occ,m in bucket)
    assign = np.full(len(T),-1,np.int32)
    b = 0
    for p,members in batches:
        for j in members:
            inds = rid[j,:p]
            assert np.all(assign[inds] == -1)
            assign[inds] = np.arange(b,b+p,dtype=np.int32)
        b += p
    assert np.all(assign >= 0)
    return assign

def audit(T,assign):
    unions = [0]*(int(assign.max())+1)
    for x,b in zip(T,assign.tolist()):
        assert b >= 0 and not (unions[b] & x)
        unions[b] |= x
    assert all(unions)
    return unions

def run():
    T,rid,period,rr,dih = enumerate14()
    a = initial_packing(T,rid,period,rr)
    unions = audit(T,a)
    np.save(ROOT/'initial-bins.npy',a,allow_pickle=False)
    bs,ts = wordsets(unions),wordsets(T)
    rows = [(o[0],len(o),nhit(T[o[0]],bs),nhit(T[o[0]],ts)) for o in dih]
    good = [i for i,_,b,_ in rows if b <= K]
    np.save(ROOT/'initial-removal.npy',np.array(good,dtype=np.int32),allow_pickle=False)
    np.save(ROOT/'initial-stats.npy',np.array(rows,dtype=np.int32),allow_pickle=False)
    print("directory",ROOT)
    print("triangulations, rotation and dihedral orbits:",len(T),len(rr),len(dih))
    print("verified bins:",len(unions),"size histogram:",
          sorted(Counter(np.bincount(a).tolist()).items()))
    print("uncovered ears per bin:",
          sorted(Counter(14-(u&E).bit_count() for u in unions).items()))
    print("certified orbits, triangulations:",len(good),
          sum(n for i,n,b,q in rows if b<=K))
    for label,col in [('fewest bins',2),('smallest Q',3)]:
        row = min(rows,key=lambda r:(r[col],r[0]))
        print(label,"(index, orbit size, hit bins, pool size)",row,
              "anchor",[chords[j] for j in bits(T[row[0]])])
    print("assignment SHA256:",hashlib.sha256(a.astype('<i4').tobytes()).hexdigest())

if __name__ == '__main__':
    run()
'''
script = root / "experiment.py"
script.write_text(source)
exec(compile(source, str(script), "exec"), {"__name__":"__main__", "__file__":str(script)})
```
