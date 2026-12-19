```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import numpy as np

def certify(s):
    N = 2*s+1
    k = 2*N+1
    anchors = tuple(range(2,N,2))
    gaps = tuple(range(1,N+1,2))
    pairs = tuple(combinations(range(4),2))
    bases = tuple(combinations(anchors,4))
    bands = np.arange(1,N+1)
    need = np.arange(1,5)
    le = lambda v,u: all(x<=y for x,y in zip(v,u))
    bounded_rows = np.array(list(combinations_with_replacement(range(1,k),4)),dtype=np.int16)
    stats = Counter()

    def forms(v,U):
        # Return the constant and every gap coefficient, without saturating
        # gaps at any numerical rank. A band letter has both signed images.
        v = np.asarray(v,dtype=np.int16).reshape(-1,4)
        u = np.asarray(U)
        full = (v[:,:,None]<=u).sum(axis=1)
        assert np.all(full>=need)
        cut = []
        for j in range(4):
            rest = full-(v[:,j,None]<=u)
            cut.append(u[np.argmax(rest<need,axis=1)])
        cut = np.stack(cut,axis=1)[:,:,None]
        B = (bands<=cut).sum(axis=1)+(k-bands<=cut).sum(axis=1)
        c = B[:,1::2].sum(axis=1)-np.take_along_axis(B,np.minimum(v,k-v)-1,axis=1).sum(axis=1)
        for inds in [(i,) for i in range(4)]+list(pairs):
            y = v.copy()
            y[:,inds] = k-y[:,inds]
            c += (np.sort(y,axis=1)<=u).all(axis=1)
        return np.column_stack((c,B[:,::2]))

    def local(A,U,occ,size):
        # Expand each occupied gap into size distinct magnitudes. Project
        # actual reflection images back to bands only AFTER testing equality.
        lab = [r for r in bands for _ in range(1 if r%2==0 else size*int((r-1)//2 in occ))]
        n = len(lab)
        K = 2*n+1
        amap = {r:i for i,r in enumerate(lab,1) if r%2==0}
        def encode(t):
            return amap[t] if t<=N else K-amap[k-t]
        def decode(t):
            return lab[t-1] if t<=n else k-lab[K-t-1]
        def lift(v):
            used = set(min(t,K-t) for t in v)
            return tuple(reversed(v))+tuple(K-r for r in range(1,n+1) if r not in used)
        x = lift(tuple(map(encode,A)))
        found = set()
        for i in range(4):
            for j in range(i,n):
                for neg in ((True,) if i==j else (False,True)):
                    y = list(x)
                    y[i],y[j] = (K-x[j],K-x[i]) if neg else (x[j],x[i])
                    if any(y[t]<=y[t+1] for t in range(3)):
                        continue
                    v = tuple(reversed(y[:4]))
                    b = tuple(map(decode,v))
                    if b!=A and le(A,b) and le(b,U) and tuple(y)==lift(v):
                        found.add(b)
        return found

    for p,h,a,b in bases:
        A,C = (p,a,b,k-h),(p,b,k-a,k-h)
        for E in bases:
            if len({p,h,a,b,*E})!=s:
                continue
            for sg in product(range(2),repeat=4):
                U = tuple(sorted(k-r if neg else r for r,neg in zip(E,sg)))
                if not le(C,U):
                    continue
                stats["templates"] += 1
                f = forms([A,C,U],U)
                qa,qc = f[:2]-f[2]
                assert np.all(qc<=qa) and np.all(qc>=0)
                if qa[0]!=0:
                    continue
                free = np.flatnonzero(qa[1:]==0).tolist()
                cache = {}
                envelope = None
                for mask in range(1<<len(free)):
                    occ = {i for j,i in enumerate(free) if mask>>j&1}
                    vs = local(A,U,occ,1)
                    assert vs==local(A,U,occ,2)
                    stats["equal_literal_class_checks"] += 1
                    new = list(vs-cache.keys())
                    if new:
                        cache.update(zip(new,forms(new,U)-f[2]))
                    g = np.array([int(i in occ) for i in range(s+1)])
                    # 0 = empty, 1 = at most one, 2 = unbounded (NOT size two).
                    caps = 2*g
                    for v in vs:
                        q = cache[v]
                        assert np.all(q[1:]>=0)
                        base = q[0]+q[1:]@g
                        assert base>=0
                        if base>0:
                            break
                        caps[(g==1)&(q[1:]>0)] = 1
                    else:
                        stats["accepted_profiles"] += 1
                        envelope = caps if envelope is None else np.maximum(envelope,caps)
                if envelope is None:
                    continue
                stats["envelopes"] += 1
                v = bounded_rows[np.all((bounded_rows>=A)&(bounded_rows<=U),axis=1)]
                m = np.minimum(v,k-v)
                usage = (m[:,:,None]==bands).sum(axis=1)
                guse = usage[:,::2]
                ok = np.all(usage[:,1::2]<=1,axis=1)&np.all((envelope==2)|(guse<=envelope),axis=1)
                v,guse = v[ok],guse[ok]
                q = forms(v,U)-f[2]
                at_min = q[:,0]+(q[:,1:]*guse).sum(axis=1)
                movable = (envelope==2)|(guse<envelope)
                stats["realizable_rows"] += len(v)
                stats["nonzero_defects_at_minimal_realization"] += np.count_nonzero(at_min)
                stats["movable_coefficients_checked"] += np.count_nonzero(movable)
                stats["nonzero_movable_coefficients"] += np.count_nonzero(q[:,1:][movable])
                assert not np.any(at_min) and not np.any(q[:,1:][movable])
    print("support",s,dict(stats),flush=True)
    return stats

total = Counter()
for s in range(4,9):
    total.update(certify(s))
print("ALL RANKS:",dict(total))
```
