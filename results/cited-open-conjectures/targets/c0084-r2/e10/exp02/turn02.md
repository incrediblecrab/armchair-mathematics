```python
from collections import Counter
from itertools import permutations, product
from time import monotonic
import numpy as np

R = np.array([(1,0,0),(0,1,0),(0,0,1),(1,-1,0),(1,1,0),
              (1,0,-1),(1,0,1),(0,1,-1),(0,1,1)], dtype=np.int64)
C = R.copy()
C[:3] *= 2
H = np.array([3,2,1])
SH = np.array([[6,5,1],[2,3,1],[3,2,-1]])  # 8*s_j(b), j=0,1,3
resstride = np.array([64,8,1])
hval = np.zeros((512,3), dtype=np.int64)
vval = hval.copy()
shift = np.zeros((512,3,3), dtype=np.int64)
for perm in permutations(range(3)):
    for signs in product((1,-1), repeat=3):
        h = H[list(perm)] * signs
        r = (h % 8) @ resstride
        hval[r] = h
        vval[r] = (1 + np.array(perm)) * signs
        shift[r] = SH[:,list(perm)] * signs - h

def lengths(p):
    return np.abs((p @ R.T)//8).sum(axis=-1)

def obj(p):
    r = (p % 8) @ resstride
    return ((p-hval[r])//8).tolist(), vval[r].tolist()

def search(N, nu):
    coset = (8*N*np.array(nu)+H)[None,:]
    for j in range(3):
        coset = np.concatenate((coset, coset + shift[(coset%8)@resstride,j]))
    ls = lengths(coset)
    w = coset[ls.argmax()]
    L = int(ls.max())
    assert np.count_nonzero(ls==L)==1

    B = 1 << (16*(L+3)).bit_length()
    stride = np.array([B*B,B,1], dtype=np.int64)
    def decode(keys):
        return (keys[:,None]//stride)%B - B//2

    pending = [{} for _ in range(9)]
    states, edges = [], []
    sizes, jumps, ndet, first, moves, walls = [], Counter(), Counter(), Counter(), Counter(), Counter()
    eligible = flat = positive = onwall = failures = 0
    best = None
    ALL, INF = 511, 99

    for d in range(9):
        keys = (np.array([(w+B//2)@stride]) if d==0
                else np.unique(pending[d][d-1][0]))
        P = decode(keys)
        X = P @ R.T
        n = len(keys)
        sizes.append(n)
        assert np.all(np.abs(X//8).sum(axis=1)==L-d)
        res = (P%8) @ resstride
        assert np.all(hval[res,0]!=0)
        e = np.ones(n, dtype=bool)
        for j in range(3):
            e &= lengths(P+shift[res,j])==L-d-1
        if d==0:
            assert e[0]
        ch = (X>0) @ (1 << np.arange(9))
        lam = (P-hval[res])//8
        onwall += int(((lam @ R.T)==0).any(axis=1).sum())

        E = []
        q = np.full(n,-d,dtype=np.int64)
        for t,(lower,upper) in pending[d].items():
            i = np.searchsorted(keys,lower)
            assert np.all(i<n) and np.array_equal(keys[i],lower)
            q += np.bincount(i,minlength=n)
            E.append((t,i,upper))
            jumps[d-t] += len(i)
        pending[d].clear()
        edges.append(E)
        assert np.all(q>=0)
        positive += int((q>0).sum())
        eligible += int(e.sum())
        flat += int((e & (q==0)).sum())

        cm = np.where(q>0,0,INF)
        am = cm.copy()
        cw = np.where(q>0,ALL,0)
        aw = cw.copy()
        count = np.zeros(n,dtype=np.int64)
        jump = np.full(n,INF)
        for t,i,j in E:
            _,qy,ey,cy,mcy,may,wcy,way = states[t]
            delta = ch[i]^cy[j]
            mask = np.where(delta==0,ALL,np.where((delta & (delta-1))==0,delta,0))
            np.minimum.at(am,i,may[j]+(delta!=0))
            np.bitwise_or.at(aw,i,way[j]&mask)
            if t==d-1:
                np.minimum.at(cm,i,mcy[j]+(delta!=0))
                np.bitwise_or.at(cw,i,wcy[j]&mask)
            good = ey[j] & (qy[j]>0)
            count += np.bincount(i[good],minlength=n)
            np.minimum.at(jump,i[good],d-t)
        assert np.array_equal(cm<INF,am<INF)
        states.append((P,q,e,ch,cm,am,cw,aw))
        critical = np.flatnonzero(e & (q==0) & (cm<INF))
        ndet.update(count[critical].tolist())
        first.update(np.where(count[critical]>0,jump[critical],0).tolist())
        moves.update(zip(cm[critical].tolist(),am[critical].tolist()))
        walls.update(zip((cw[critical]==0).tolist(),(aw[critical]==0).tolist()))
        failures += int((count[critical]==0).sum())
        if len(critical):
            a = critical[np.lexsort((-cm[critical],-jump[critical],count[critical]))[0]]
            key = (int(count[a]),-int(jump[a]),-int(cm[a]),d,int(a))
            if best is None or key<best:
                best = key
        if d==8:
            break

        pieces = {dd:([],[]) for dd in range(d+1,9,2)}
        for b,c in enumerate(C):
            s = X[:,b]
            z = s//8
            lo,hi = np.minimum(z,0)+1,np.maximum(z,0)
            # Downward reflections are precisely the separating hyperplanes.
            # Along this string length is sum_beta |base_beta + k*D_beta|,
            # hence convex. Scan inward from both ends, stopping below L-8.
            D = R @ c
            base = (X-s[:,None]*D)//8
            remaining = hi+1
            for side in (1,-1):
                i = np.flatnonzero(lo<=hi) if side==1 else np.flatnonzero(remaining<=hi)
                k = lo[i] if side==1 else hi[i]
                while i.size:
                    dd = L-np.abs(base[i]+k[:,None]*D).sum(axis=1)
                    assert np.all(dd>d) and np.all((dd-d)%2==1)
                    keep = dd<=8
                    v = i[keep]
                    lower = keys[v]+(8*k[keep]-s[v])*(c@stride)
                    kept_depth = dd[keep]
                    for dep,(xs,ys) in pieces.items():
                        take = kept_depth==dep
                        if take.any():
                            xs.append(lower[take])
                            ys.append(v[take])
                    if side==1:
                        remaining[i[~keep]] = k[~keep]+1
                        more = keep & (k<hi[i])
                    else:
                        more = keep & (k>remaining[i])
                    i,k = i[more],k[more]+side
        for dd,(xs,ys) in pieces.items():
            if xs:
                pending[dd][d] = np.concatenate(xs),np.concatenate(ys)

    print("N,nu,w,L",N,nu,obj(w),L,"ranks",sizes,"edges",sorted(jumps.items()),
          "eligible,flat_eligible,positive_all,onwall", (eligible,flat,positive,onwall),
          "critical,fail",(sum(ndet.values()),failures),
          "detector_count",sorted(ndet.items()),"first_jump",sorted(first.items()),
          "min_chamber_changes(cover,all)",sorted(moves.items()),
          "two_distinct_walls_required(cover,all)",sorted(walls.items()),flush=True)
    if best is not None:
        d,i = best[-2:]
        def item(t,j):
            P,q,*_ = states[t]
            return (*obj(P[j]),L-t,L+int(q[j]))
        endpoints = [item(t,int(j)) for t,a,b in edges[d]
                     for j in b[a==i] if states[t][2][j]]
        path = [item(d,i)]
        while states[d][1][i]==0:
            _,_,_,ch,cm,*_ = states[d]
            t,a,b = next(edge for edge in edges[d] if edge[0]==d-1)
            ys = b[a==i]
            hit = ys[states[t][4][ys]+(states[t][3][ys]!=ch[i])==cm[i]]
            d,i = t,int(hit[0])
            path.append(item(d,i))
        print("example (lambda,signed_rows,length,degree): path",path,
              "complete_eligible_up",endpoints,flush=True)
    return sum(ndet.values()),failures

start = monotonic()
tot = np.zeros(2,dtype=np.int64)
done = 0
for N,base,sign in product((4,8),((6,4,2),(4,-2,6),(-2,6,4)),(1,-1)):
    nu = tuple(sign*t for t in base)
    print("starting",N,nu,flush=True)
    tot += search(N,nu)
    done += 1
    if monotonic()-start>200:
        break
print("completed_tops,critical,failures",done,*tot.tolist(),flush=True)
```
