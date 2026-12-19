```python
from itertools import combinations as C, permutations
from collections import Counter
import base64, gzip, json, tempfile
import numpy as np

def out(*x):
    print(*x, flush=True)

def mask(I):
    return sum(1 << i for i in I)

# Each increasing quadruple is two disjoint pairs, with no overcount.
pairs = list(C(range(16), 2))
pi, pj = np.array(pairs).T
pair_id = {p:i for i,p in enumerate(pairs)}
qa, qb = np.array([(pair_id[i,j], pair_id[k,l])
                   for i,j,k,l in C(range(16),4)]).T

misses = []
unresolved = []
for d in (2,3,4):
    P = 3**d
    pw = 3**np.arange(d)
    X = (np.arange(P)[:,None] // pw) % 3
    add = (((X[:,None]+X[None,:]) % 3) @ pw).astype(np.uint8)
    sub = (((X[:,None]-X[None,:]) % 3) @ pw).astype(np.uint8)
    third = ((-(X[:,None]+X[None,:]) % 3) @ pw).astype(np.uint8)
    frame = (0, *map(int,pw))
    F = X[list(frame)]
    bary = np.column_stack((1-X.sum(axis=1), X))
    perm = np.array([((bary @ F[list(p)]) % 3) @ pw
                     for p in permutations(range(d+1))], dtype=np.uint8)

    def removal_counts(rows):
        result = []
        for start in range(0,len(rows),48):
            t = np.asarray(rows[start:start+48], dtype=int)
            assert t.shape[1] == 16
            target = (X[t].sum(axis=1) % 3) @ pw
            ps = add[t[:,pi], t[:,pj]]
            result.extend(np.count_nonzero(
                add[ps[:,qa], ps[:,qb]] == target[:,None], axis=1).tolist())
        return result

    def layers(tokens):
        R = np.zeros((len(tokens)+1,P), dtype=bool)
        R[0,0] = True
        for a in tokens:
            R[1:] |= R[:-1][:,sub[:,a]]
        return R

    # Start with a frame. Extend one point at a time; identify two
    # extensions iff some ordered affine frame gives identical coordinates.
    reps = [(frame,1)]
    for n in range(d+2,11):
        pending = {}
        h = n-d-1
        pack = P**np.arange(h-1,-1,-1,dtype=np.int64)
        for S,_ in reps:
            forbidden = set(S) | {int(third[a,b]) for a,b in C(S,2)}
            for v in range(P):
                if v not in forbidden:
                    E = sorted((*S[d+1:],v))
                    pending[int(E @ pack)] = frame + tuple(E)
        if not pending:
            break

        B = np.array(list(C(range(n),d+1)))
        Eidx = np.array([sorted(set(range(n))-set(b)) for b in B])
        def normalized_images(S):
            pts = X[list(S)]
            M = (pts[B[:,1:]] - pts[B[:,0],None,:]) % 3
            eye = np.broadcast_to(np.eye(d,dtype=int), M.shape)
            A = np.concatenate((M,eye),axis=2)
            idx = np.arange(len(B))
            good = np.ones(len(B),dtype=bool)
            for j in range(d):
                p = j + (A[:,j:,j] != 0).argmax(axis=1)
                good &= A[idx,p,j] != 0
                A[:,j,:], A[idx,p,:] = A[idx,p,:].copy(), A[:,j,:].copy()
                A[:,j,:] = A[:,j,:]*A[:,j,j,None] % 3
                f = A[:,:,j].copy()
                f[:,j] = 0
                A = (A - f[:,:,None]*A[:,j,None,:]) % 3
            inv = A[good,:,d:]
            assert np.all((M[good] @ inv) % 3 == eye[good])
            dx = pts[Eidx[good]] - pts[B[good,0],None,:]
            labels = (((dx @ inv) % 3) @ pw).astype(np.uint8)
            images = np.sort(perm[:,labels],axis=-1)
            return np.unique(images.astype(np.int64) @ pack).tolist()

        reps = []
        while pending:
            k = min(pending)
            S = pending[k]
            orbit = normalized_images(S)
            assert k in orbit
            for z in orbit:
                pending.pop(z,None)
            reps.append((S,len(orbit)))

        norm = sum(v for _,v in reps)
        if n == 9:
            assert norm == {3:18,4:431115}[d]
        if n < 8:
            continue
        out("dimension, size, cap orbits, frame-normalized caps:",d,n,len(reps),norm)
        b = 16-n
        choices = list(C(range(n),b))
        weighted = bad = normbad = 0
        lo, hi = 1821, 0
        after_doubles = bad17 = normbad17 = 0
        absorbed = Counter()
        for S,vol in reps:
            rows = [S + tuple(S[i] for i in D) for D in choices]
            counts = removal_counts(rows)
            lo,hi = min(lo,min(counts)),max(hi,max(counts))
            failed = {mask(D) for D,c in zip(choices,counts) if c == 0}
            weighted += len(choices)
            bad += len(failed)
            normbad += vol*len(failed)
            if failed:
                misses.append([d,list(S),b,sorted(failed)])
                # At weight 16 the ten multiplicities all equal 2 mod 3.
                # Reserve two single terms at one point per active residue,
                # independently of all triple tokens. A full t-token sumset
                # absorbs every possible carry of 36-3t reserved terms.
                leftover = layers(S+S)
                remain = []
                for D,tok in zip(choices,rows):
                    m = mask(D)
                    if m not in failed:
                        continue
                    R = layers(tok)
                    assert not R[12,0]
                    t = next((t for t in range(11,-1,-1)
                              if d == 4 and 0 < 36-3*t <= 2*n
                              and leftover[36-3*t,0] and R[t].all()),None)
                    if t is None:
                        remain.append(m)
                    else:
                        absorbed[t] += 1
                if remain:
                    unresolved.append([d,list(S),b,remain])
            if n == 10:
                remain17 = []
                for D in C(range(10),7):
                    m = mask(D)
                    if any((m ^ (1<<i)) not in failed for i in D):
                        continue
                    after_doubles += 1
                    deletions = [S[:j]+S[j+1:] + tuple(S[i] for i in D)
                                 for j in range(10) if j not in D]
                    if not any(removal_counts(deletions)):
                        remain17.append(m)
                if remain17:
                    bad17 += len(remain17)
                    normbad17 += vol*len(remain17)
                    misses.append([d,list(S),7,remain17])
                    unresolved.append([d,list(S),7,remain17])
        out("profile, orbit-rep weight placements, misses, normalized misses, "
            "min/max indexed four-token removals:",(n,b),weighted,bad,normbad,(lo,hi))
        out("weight-16 misses certified for every lift by full carry layer:",dict(absorbed))
        if n == 10:
            out("(10,7) placements, all doubled deletions miss, all deletions miss, "
                "normalized all-deletion misses:",120*len(reps),after_doubles,bad17,normbad17)

data = json.dumps({"misses":misses,"unresolved":unresolved},
                  separators=(",",":")).encode()
blob = gzip.compress(data,mtime=0)
with tempfile.NamedTemporaryFile(prefix="egz10_",suffix=".json.gz",delete=False) as f:
    f.write(blob)
    path = f.name
out("retained records: [dimension, little-endian ternary point labels, "
    "number doubled, doubled-index bitmasks]")
out("unresolved placements:",sum(len(z[3]) for z in unresolved),
    "first unresolved records:",[(x[:3],x[3][:10]) for x in unresolved[:5]])
out("all records file:",path,"compressed bytes:",len(blob))
if len(blob) <= 9000:
    out("portable gzip+base64:",base64.b64encode(blob).decode())
```
