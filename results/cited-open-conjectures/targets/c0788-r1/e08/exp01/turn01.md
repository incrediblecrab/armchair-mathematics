```python
from itertools import combinations, permutations
from math import comb
from collections import Counter
import gzip, hashlib, json, tempfile
import numpy as np

# One direction at a time. Cell 7*a+t has parity label a and quotient
# coordinate t. All permutations of the four parity labels are affine.
maps = [tuple(7*p[a] + (u*t+v) % 7 for a in range(4) for t in range(7))
        for p in permutations(range(4)) for u in range(1,7) for v in range(7)]

def vectors(h, total, lo, hi):
    if h == 0:
        if total == 0:
            yield ()
        return
    for x in range(max(lo, total-hi*(h-1)), min(hi, total-lo*(h-1))+1):
        for tail in vectors(h-1, total-x, lo, hi):
            yield (x,) + tail

def projected_dp(A, d):
    c = Counter((a, x if d == 7 else (y-d*x) % 7) for a,x,y in A)
    dp = np.full((15,4,7), -1000, dtype=np.int16)
    dp[0,0,0] = 0
    for (a,t), m in sorted(c.items()):
        old = dp.copy()
        for k in range(1,m+1):
            idx = np.arange(4) ^ (a if k % 2 else 0)
            z = np.roll(old[:-k,idx,:], k*t, axis=2)
            np.maximum(dp[k:], z+k*(m-k), out=dp[k:])
    return max(-1, int(dp[14,0,0]))

def crt(b, t):
    return t + 7*((b-t) % 2)

def direct(A):
    B = [(crt(a&1,x),crt(a>>1,y)) for a,x,y in A]
    assert len(set(B)) == len(B) == 29
    dp = np.zeros((15,14,14), dtype=np.int64)
    dp[0,0,0] = 1
    trace = [dp.copy()]
    for x,y in B:
        dp[1:] += np.roll(dp[:-1], (x,y), axis=(1,2))
        trace.append(dp.copy())
    assert int(dp[14].sum()) == comb(29,14)
    n = int(dp[14,0,0])
    if not n:
        print("COUNTEREXAMPLE in C14^2:", B, "D14(0) =", n, flush=True)
        return n, ()
    j,x,y = 14,0,0
    witness = []
    for i in range(len(B)-1,-1,-1):
        if j and trace[i][j,x,y] == 0:
            u,v = B[i]
            witness.append((u,v))
            j,x,y = j-1,(x-u)%14,(y-v)%14
    assert (j,x,y) == (0,0,0) and len(witness) == 14
    return n, tuple(sorted(witness))

path = tempfile.NamedTemporaryFile(prefix="projection14-",suffix=".jsonl.gz",
                                   delete=False).name
digest = hashlib.sha256()
def record(f, obj):
    line = (json.dumps(obj,separators=(",",":"))+"\n").encode()
    digest.update(line)
    f.write(line)

with gzip.open(path,"wb") as out:
    for h in (5,6):
        # Exhaust *all* profiles supported on h cells in a fixed direction.
        # Enumerating k in a batch amortizes the max-slack test over all
        # capacities on this support. A success is stored as a dominance cut.
        C = np.array(list(vectors(h,29,1,7)),dtype=np.int16)
        W = np.array([comb(7,i) for i in range(8)],dtype=np.int64)[C].prod(axis=1)
        K = np.array(list(vectors(h,14,0,7)),dtype=np.int16)
        K = K[np.argsort((K*K).sum(axis=1),kind="stable")]
        seen = set()
        reps = cuts = labelled = bad = bad_dirs = 0
        badprofiles = Counter()
        checked = set()
        fallback = Counter()
        for S in combinations(range(28),h):
            if S in seen:
                continue
            orbit = {tuple(sorted(m[i] for i in S)) for m in maps}
            seen.update(orbit)
            mult = len(orbit)
            reps += 1
            q = np.array(S,dtype=np.int16)
            a,t = q//7,q%7
            feasible = (((K @ (a&1)) % 2 == 0) &
                        ((K @ (a>>1)) % 2 == 0) & ((K @ t) % 7 == 0))
            remaining = np.arange(len(C))
            for k in K[feasible]:
                E = C[remaining]-k
                ok = (E.min(axis=1)>=0) & (E @ k >= 6)
                if not ok.any():
                    continue
                # Shrink all witnesses simultaneously, putting extra units
                # on largest k first. Each (S,b,k) eliminates all c >= b.
                ext = E[ok]
                b = np.broadcast_to(k,ext.shape).copy()
                need = np.full(len(b),6,dtype=np.int16)
                for i in np.argsort(-k,kind="stable"):
                    ki = int(k[i])
                    if not ki or not need.any():
                        break
                    take = np.minimum(ext[:,i], (need+ki-1)//ki)
                    b[:,i] += take
                    need = np.maximum(0,need-ki*take)
                assert not need.any() and ((b-k) @ k >= 6).all()
                bs = np.unique(b,axis=0).tolist()
                record(out,["cuts",S,k.tolist(),bs])
                cuts += len(bs)
                remaining = remaining[~ok]
                if not len(remaining):
                    break
            labelled += mult*int(W.sum())
            bad += mult*int(W[remaining].sum())
            bad_dirs += mult*len(remaining)
            for i in remaining:
                c = C[i]
                p = tuple(sorted(sum(int(c[j]) for j in range(h) if a[j]==v)
                                 for v in range(4)))
                badprofiles[p] += mult*int(W[i])
                if p in checked:
                    continue
                checked.add(p)
                A = [(int(v),x,int(y)) for v,y,n in zip(a,t,c) for x in range(n)]
                scores = [projected_dp(A,d) for d in range(8)]
                assert scores[0] < 6
                if max(scores) >= 6:
                    fallback["another direction passes"] += 1
                else:
                    n,T = direct(A)
                    fallback["all directions fail; positive D" if n else "D zero"] += 1
                    record(out,["point-cut",A,T] if n else ["counterexample",A])
        assert len(seen) == comb(28,h)
        assert labelled == comb(28,h)*sum((-1)**i*comb(h,i)*comb(7*(h-i),29)
                                          for i in range(h+1))
        print(dict(cells=h,support_orbits=reps,cuts=cuts,
                   labelled_placements=labelled,primary_direction_fails=bad,
                   failed_labelled_capacity_vectors=bad_dirs,
                   failure_profiles=len(badprofiles),one_lift_per_failure_profile=dict(fallback)),
              flush=True)
        print("failure profile weights:",sorted(badprofiles.items()),flush=True)
print("Replay cuts (uncompressed SHA256):",path,digest.hexdigest())
```
