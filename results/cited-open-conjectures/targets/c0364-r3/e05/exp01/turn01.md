```python
import time
from collections import Counter
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix

rng = np.random.default_rng(731802)
CAP = 33  # A result of 33 certifies at least 33, not exactly 33.

def rank_lower(A, p=1009):
    # A nonzero minor modulo p is a nonzero integer minor.
    A = A.copy() % p
    r = 0
    for j in range(A.shape[1]):
        k = np.flatnonzero(A[r:, j])
        if not len(k):
            continue
        i = r + int(k[0])
        A[[r, i]] = A[[i, r]]
        v = (A[r] * pow(int(A[r, j]), -1, p)) % p
        A[r+1:] = (A[r+1:] - A[r+1:, j:j+1] * v) % p
        r += 1
        if r == len(A):
            break
    return r

def tableaux(boundary, cap, seconds=0.8):
    lam, mu, nu = boundary
    n = len(lam)
    mu = tuple(v for v in mu if v)
    widths = [v-l for v,l in zip(nu,lam)]
    assert min(widths) >= 0 and sum(widths) == sum(mu)
    future = [sum(widths[i+1:]) for i in range(n)]
    found, path = [], []
    deadline = time.monotonic() + seconds
    calls = 0

    def visit(i, used, prev):
        nonlocal calls
        calls += 1
        if calls % 512 == 0 and time.monotonic() > deadline:
            raise TimeoutError
        if i == n:
            assert used == mu
            found.append(tuple(path))
            return
        k = min(i+1, len(mu))
        lo = [max(0, mu[j]-used[j]-future[i]) for j in range(k)]
        hi = [min(mu[j]-used[j], used[j-1]-used[j] if j else widths[i])
              for j in range(k)]
        if any(a>b for a,b in zip(lo,hi)):
            return
        sl = [0]*(k+1)
        sh = [0]*(k+1)
        above = []
        end = lam[i-1] if i else nu[i]
        for j in range(k):
            above.append(end)
            if j < len(prev):
                end += prev[j]
        for j in reversed(range(k)):
            sl[j] = sl[j+1]+lo[j]
            sh[j] = sh[j+1]+hi[j]
        row = [0]*k

        def fill(j, rem):
            if len(found) >= cap:
                return
            if j == k:
                if rem == 0:
                    t = tuple(row)
                    path.append(t)
                    visit(i+1, tuple(u+(t[z] if z<k else 0)
                                     for z,u in enumerate(used)), t)
                    path.pop()
                return
            lower = max(lo[j], rem-sh[j+1])
            upper = min(hi[j], rem-sl[j+1],
                        above[j]-lam[i]-(widths[i]-rem))
            for a in range(lower, upper+1):
                row[j] = a
                fill(j+1, rem-a)
                if len(found) >= cap:
                    break
        fill(0, widths[i])
    try:
        visit(0, (0,)*len(mu), ())
    except TimeoutError:
        return None
    return found

def experiment(n):
    pts = [(x,s-x) for s in range(n+1) for x in range(s+1)]
    idx = {pt:i for i,pt in enumerate(pts)}
    N = len(pts)
    I = [i for i,(x,y) in enumerate(pts) if x*y and x+y<n]
    B = [i for i in range(N) if i not in I]
    x, y = np.array(pts, dtype=np.int64).T
    rows = []
    for a,b in [((1,0),(0,1)), ((0,1),(-1,1)), ((-1,1),(-1,0))]:
        for u,v in pts:
            corners = [(u,v), (u+a[0],v+a[1]), (u+b[0],v+b[1]),
                       (u+a[0]+b[0],v+a[1]+b[1])]
            if all(w in idx for w in corners):
                z = np.zeros(N, dtype=np.int64)
                z[[idx[w] for w in corners]] = [-1,1,1,-1]
                rows.append(z)
    R = np.array(rows)
    RI, RB = R[:,I], R[:,B]
    E = np.zeros((3,N), dtype=np.int64)
    E[0,idx[0,0]] = 1
    E[1,[idx[n,0],idx[n-1,0]]] = [1,-1]
    E[2,[idx[0,n],idx[1,n-1]]] = [1,-1]
    A = csc_matrix(np.vstack((R,E)))
    Z = np.zeros(A.shape[0])
    integrality = np.ones(N)
    bounds = Bounds(np.full(N,-np.inf), np.full(N,np.inf))

    def bd(H):
        sides = [[idx[i,0] for i in range(n+1)],
                 [idx[n-i,i] for i in range(n+1)],
                 [idx[0,i] for i in range(n+1)]]
        assert not np.any(H[B] % 2)
        out = tuple(tuple(map(int,np.diff(H[s]//2))) for s in sides)
        assert all(min(t)>=0 and all(a>=b for a,b in zip(t,t[1:])) for t in out)
        return out

    def make_hive(lam, tab):
        return np.array([sum(lam[:a+b])+sum(sum(row[:b]) for row in tab[:a+b])
                         for a,b in pts], dtype=np.int64)

    def valid(H):
        s = R@H
        return (not np.any(E@H) and min(s)>=0 and not np.any(H[B]%2)
                and np.any(H[I]%2) and rank_lower(RI[s==0])==len(I))

    stats, counts, cache, seen = Counter(), Counter(), {}, set()
    best = CAP+1
    def inspect(H):
        nonlocal best
        key = bd(H)
        if key in cache:
            return
        ts = tableaux(key,CAP)
        c = None if ts is None else len(ts)
        cache[key] = c
        counts[str(c)] += 1
        if c is None:
            return
        if c < best:
            best = c
            print("BEST",n,"count/cap",c,"boundary",key,
                  "doubled_hive_diagonals",
                  [[int(H[idx[a,s-a]]) for a in range(s+1)] for s in range(n+1)],
                  "tight_rank",rank_lower(RI[(R@H)==0]),flush=True)
        if c == 3:
            P = [make_hive(key[0],t) for t in ts]
            assert all(min(R@p)>=0 and not np.any(2*p[B]-H[B]) for p in P)
            sums = {tuple(p+q) for i,p in enumerate(P) for q in P[i:]}
            assert tuple(H) not in sums
            print("BASE_THREE",n,key,"tableaux",ts,"H",H.tolist(),
                  "distinct_pair_sums",len(sums),flush=True)
            if len(sums)==5:
                for m in (2,3,4):
                    bm = tuple(tuple(m*z for z in t) for t in key)
                    tm = tableaux(bm, max(33,(m+1)*(m+2)//2+1), 4)
                    print("STRETCH",m,None if tm is None else len(tm),flush=True)

    def branch(H):
        assert valid(H)
        hk = tuple(H)
        if hk in seen:
            return
        seen.add(hk)
        inspect(H)
        s = R@H
        cons = LinearConstraint(A,Z,np.r_[s//2,[0,0,0]])
        # Different positive objectives can find incomparable feasible subtractions.
        for _ in range(3):
            obj = -(rng.integers(1,17,len(R)) @ R)
            res = milp(obj, integrality=integrality, bounds=bounds, constraints=cons,
                       options={"time_limit":0.45,"mip_rel_gap":0.0})
            if res.x is None:
                continue
            G = np.rint(res.x).astype(np.int64)
            g = R@G
            if np.any(E@G) or min(g)<0 or np.any(2*g>s):
                continue
            D = H-2*G
            if not np.any(g) or tuple(D) in seen:
                continue
            assert valid(D)
            seen.add(tuple(D))
            stats["verified_reductions"] += 1
            inspect(D)

    # Positive control: disjoint skew rows, ballot words with two letters.
    widths = [1,1,1,2,1,1,1] if n==7 else [1]*8
    one = [2,1,0,4,0,1,0] if n==7 else [2,1,0,2,2,0,1,0]
    lam2 = [2*sum(widths[i+1:]) for i in range(n)]
    H0 = make_hive(lam2,[(a,2*w-a) for a,w in zip(one,widths)])
    branch(H0)

    t0 = time.monotonic()
    for trial in range(6000):
        if time.monotonic()-t0 > 103:
            break
        if trial%8==0:
            # Integral feasible seeds with nonuniform boundary curvatures.
            seed = np.zeros(N,dtype=np.int64)
            for direction in (x,y,x+y):
                gaps = rng.integers(0, 3 if trial%24 else 2, n-1)
                for j,w in enumerate(gaps,1):
                    seed -= w*np.maximum(direction-j,0)
            p = seed[idx[n-1,0]]-seed[idx[n,0]]
            q = p+seed[idx[1,n-1]]-seed[idx[0,n]]
            seed = seed+p*x+q*y
            assert min(R@seed)>=0 and not np.any(E@seed)
            rhs = RB@seed[B]
        stats["LP_samples"] += 1
        sol = linprog(rng.normal(size=len(I)),A_ub=-RI,b_ub=rhs,
                      bounds=(None,None),method="highs-ds")
        if not sol.success:
            continue
        v = 2*sol.x
        w = np.rint(v).astype(np.int64)
        if np.max(np.abs(w-v))>1e-7 or not np.any(w%2):
            continue
        H = 2*seed
        H[I] = w
        if valid(H):
            stats["verified_half_integral_samples"] += 1
            branch(H)
    print("SUMMARY",n,dict(stats),"distinct_verified_hives",len(seen),
          "distinct_boundaries_by_capped_LR_count",dict(counts),flush=True)

for n in (7,8):
    experiment(n)
```
