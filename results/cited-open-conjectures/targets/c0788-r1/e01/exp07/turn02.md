```python
from itertools import product, groupby
from math import comb, gcd
from time import monotonic
import numpy as np

def seven(n, deadline):
    m = n // 3
    c = (2*m + 2)//3
    N = 3*n
    assert n == 3*m and m >= 3 and m % 2 and 2*(c-1) >= m-1

    # Quotient cell p = r*n+h. Translate a longest run to cell zero.
    # These origin-fixing maps lift to automorphisms preserving stride-three runs.
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    unseen = set(range(1, N))
    reps = []
    while unseen:
        p = min(unseen)
        reps.append(p)
        orb, todo = {p}, [p]
        while todo:
            r, h = divmod(todo.pop(), n)
            imgs = [((-r)%3,h), ((r+h)%3,h), (r,(h+m*r)%n)]
            imgs += [(r,u*h%n) for u in units]
            for s,z in imgs:
                q = s*n+z
                if q not in orb:
                    orb.add(q)
                    todo.append(q)
        unseen -= orb

    def shapes(rem, left, hi):
        if not left:
            if not rem:
                yield ()
            return
        for v in range(min(hi, rem-(left-1)*c), c-1, -1):
            if rem-v <= (left-1)*v:
                for tail in shapes(rem-v, left-1, v):
                    yield (v,)+tail

    cap = (1 << ((n+1)*N))-1
    rh, rr = cap//((1<<n)-1), cap//((1<<N)-1)
    ym = [((1<<(n-y))-1)*rh for y in range(n)]
    xm = [((1<<(N-x))-1)*rr for x in (0,n,2*n)]
    ops, close = {}, {}
    tags = [((p//n), (p%n)%3) for p in range(N)]
    for p in range(N):
        r,h = divmod(p,n)
        ops[p] = [(j*h%n, j*r%3, j*N) for j in range(m+1)]
        bits = [1 << ((n-j)*N + ((-j*r)%3)*n + (-j*h)%n) for j in range(1,m+1)]
        for l in range(c,m+1):
            close[p,l] = (sum(bits[:l]), sum(bits[:l-1]),
                          sum(bits[j-1] for j in range(1,l) if j*(l-j)>=m-1))

    def shift(v, op):
        if not v:
            return 0
        y,x,off = op
        if y:
            lo = v & ym[y]
            v = (lo<<y) | ((v^lo)>>(n-y))
        if x:
            lo = v & xm[x]
            v = (lo<<(x*n)) | ((v^lo)>>(N-x*n))
        return (v<<off) & cap

    # a: all profiles, b: at least one partial run, w: W >= m-1.
    # Two partial runs always suffice for w by the assertion above.
    def append(a,b,w,p,l):
        aa,bb,ww = a,b,w
        for j in range(1,l+1):
            op = ops[p][j]
            sa = shift(a,op)
            aa |= sa
            if j<l:
                bb |= sa
                ww |= sa if j*(l-j)>=m-1 else shift(b,op)
            else:
                bb |= shift(b,op)
                ww |= shift(w,op)
        return aa,bb,ww

    def exact_count(P,L,U):
        pts = [((p//n+3*(u+j))%n, p%n) for p,l,u in zip(P,L,U) for j in range(l)]
        assert len(pts)==len(set(pts))==2*n-1
        dp = np.zeros((n+1,n,n), dtype=object)
        dp[0,0,0] = 1
        for x,y in pts:
            dp[1:] += np.roll(dp[:-1], (x,y), axis=(1,2))
        return int(dp[n,0,0])

    class Hit(Exception):
        pass
    calls = leaves = offset_nodes = raw = done = 0
    all_shapes = list(shapes(2*n-1, 7, m))
    try:
        for L in all_shapes:
            # At any unresolved leaf every projected profile is narrow, hence
            # has at most one partial run. Enumerate all such count vectors.
            narrow = []
            for mid in range(-1,7):
                opts = [range(1,l) if i==mid else (0,l) for i,l in enumerate(L)]
                for k in product(*opts):
                    if sum(k)!=n:
                        continue
                    w = sum(j*(l-j) for j,l in zip(k,L))
                    if w < m-1:
                        narrow.append((k,w,sum(j*(j-1)//2 for j in k)))

            def offsets(P):
                nonlocal leaves,offset_nodes
                leaves += 1
                rs = [p//n for p in P]
                hs = [p%n for p in P]
                short = [i for i,l in enumerate(L) if l<m]
                # All full offsets are immaterial; translate to fix one short offset.
                free = short[1:]
                checks = [[] for _ in range(len(free)+1)]
                for k,w,tri in narrow:
                    if sum(j*h for j,h in zip(k,hs))%n:
                        continue
                    b0 = sum(j*r for j,r in zip(k,rs))
                    if b0%3:
                        continue
                    coeff = tuple(k[i]%m for i in free)
                    last = max((i+1 for i,t in enumerate(coeff) if t), default=0)
                    checks[last].append((tri+b0//3,w,coeff[:last]))
                def back(vals):
                    nonlocal offset_nodes
                    offset_nodes += 1
                    for base,w,co in checks[len(vals)]:
                        if (-base-sum(j*u for j,u in zip(co,vals)))%m <= w:
                            return
                    if len(vals)==len(free):
                        U = [0]*7
                        for i,u in zip(free,vals):
                            U[i]=u
                        count = exact_count(P,L,U)
                        assert count==0, (P,L,U,count)
                        print("COUNTEREXAMPLE n,L,(a,h),direct zero count:", n,L,
                              [(r+3*u,h) for p,u in zip(P,U) for r,h in [divmod(p,n)]],
                              count, flush=True)
                        raise Hit
                    for u in range(m):
                        back(vals+(u,))
                back(())

            def search(P,a,b,w,fulltags):
                nonlocal calls
                i = len(P)
                l = L[i]
                lo = P[-1]+1 if i>=3 and L[i-1]==l else 1
                for p in range(lo,N):
                    if p in P:
                        continue
                    calls += 1
                    if calls%8192==0 and monotonic()>deadline:
                        raise TimeoutError
                    anymask,partmask,heavymask = close[p,l]
                    if (w&anymask) or (b&partmask) or (a&heavymask):
                        continue
                    r,h = tags[p]
                    if l==m and any(((-r-s)%3,(-h-z)%3) in fulltags[t+1:]
                                    for t,(s,z) in enumerate(fulltags)):
                        continue
                    PP = P+(p,)
                    if i==6:
                        offsets(PP)
                    else:
                        search(PP,*append(a,b,w,p,l),
                               fulltags+((r,h),) if l==m else fulltags)

            A = append(1,0,0,0,L[0])
            for p in reps:
                ft = tuple(tags[q] for q,l in zip((0,p),L) if l==m)
                search((0,p), *append(*A,p,L[1]), ft)
            ways = comb(N,7)
            avail = 7
            for _,g in groupby(L):
                j = len(list(g))
                ways *= comb(avail,j)
                avail -= j
            raw += ways
            done += 1
        print("COMPLETE n",n,"length shapes",done,"unreduced support/length layouts",raw,
              "visited prefixes",calls,"narrow-only leaves",leaves,
              "offset search nodes",offset_nodes,"survivors 0", flush=True)
        return True
    except TimeoutError:
        print("PARTIAL n",n,"completed shapes",done,"of",len(all_shapes),
              "current L",L,"visited prefixes",calls,"narrow-only leaves",leaves,
              "offset search nodes",offset_nodes, flush=True)
    except Hit:
        pass
    return False

end = monotonic()+245
for n in (9,15,21,27,33,39,45):
    if monotonic()>end or not seven(n,end):
        break
```
