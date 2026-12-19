```python
from itertools import product, groupby
from math import gcd, factorial
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np

def tagged322(n, deadline):
    m = n//3
    assert n == 3*m and m >= 3 and m%2
    # Colors A,B,C have 3,2,2 runs. Enumerate capacities via deficits
    # from seven full runs; their sum must be m+1.
    def deficits(d, slots, lo=0):
        if slots == 0:
            if d == 0:
                yield ()
            return
        for v in range(lo, min(m-1,d//slots)+1):
            for tail in deficits(d-v, slots-1, v):
                yield (v,)+tail

    trie = {}
    raw = shapes = 0
    for da in range(m+2):
        for db in range(m+2-da):
            dc = m+1-da-db
            if sorted(((3*m-da)%3,(2*m-db)%3,(2*m-dc)%3)) != [1,2,2]:
                continue
            for A,B,C in product(deficits(da,3),deficits(db,2),deficits(dc,2)):
                if B>C:
                    continue
                groups = A,B,C
                seq = sorted(((m-d,c) for c,g in enumerate(groups) for d in g),
                             key=lambda e:(-e[0],e[1]))
                node = trie
                for e in seq:
                    node = node.setdefault(e,{})
                shapes += 1
                # 9*8*6 ordered independent tag triples; interchange B,C.
                ways = 216*(1+(B!=C))
                for g in groups:
                    term = factorial(m)//factorial(m-len(g))
                    for f in Counter(g).values():
                        term //= factorial(f)
                    ways *= term
                raw += ways

    N = 3*n
    cap = (1<<((n+1)*N))-1
    ym = [((1<<(n-y))-1)*(cap//((1<<n)-1)) for y in range(n)]
    xm = [((1<<(N-s*n))-1)*(cap//((1<<N)-1)) for s in range(3)]
    half = (m-1)//2
    units = [u for u in range(1,n,3) if gcd(u,n)==1]

    @lru_cache(None)
    def data(p,l):
        r,h = divmod(p,n)
        ops = []
        masks = [0]*3
        for j in range(1,l+1):
            wj = j*(l-j)
            typ = 2 if wj>=m-1 else int(wj>=half)
            ops.append((j*h%n,j*r%3,j*N,typ))
            bit = 1<<((n-j)*N+(-j*r%3)*n+(-j*h%n))
            for z in range(typ+1):
                masks[z] |= bit
        return ops,masks

    def shift(v,y,s,off):
        if not v:
            return 0
        if y:
            lo = v&ym[y]
            v = (lo<<y)|((v^lo)>>(n-y))
        if s:
            lo = v&xm[s]
            v = (lo<<(s*n))|((v^lo)>>(N-s*n))
        return (v<<off)&cap

    def append(a,b,w,ops):
        aa,bb,ww = a,b,w
        for y,s,off,typ in ops:
            sa = shift(a,y,s,off)
            aa |= sa
            sb = sa if typ else shift(b,y,s,off)
            bb |= sb
            ww |= sa if typ==2 else (shift(b,y,s,off) if typ else shift(w,y,s,off))
        return aa,bb,ww

    @lru_cache(None)
    def residual_profiles(seq):
        L = tuple(l for l,c in seq)
        bycolor = [tuple(i for i,(_,d) in enumerate(seq) if d==c) for c in range(3)]
        out = []
        for k in product(*[[j for j in range(l+1) if j*(l-j)<m-1] for l in L]):
            if sum(k)!=n or any(sum(k[i] for i in I)%3 for I in bycolor):
                continue
            out.append((k,sum(j*(l-j) for j,l in zip(k,L)),sum(j*(j-1)//2 for j in k)))
        return out

    def direct(P,L,U):
        pts = [((p//n+3*(u+j))%n,p%n) for p,l,u in zip(P,L,U) for j in range(l)]
        assert len(set(pts))==len(pts)==2*n-1
        dp = np.zeros((n+1,n,n),dtype=object)
        dp[0,0,0]=1
        for x,y in pts:
            dp[1:] += np.roll(dp[:-1],(x,y),axis=(1,2))
        return int(dp[n,0,0])

    class Hit(Exception):
        pass
    calls = leaves = extra_wide = nodes = finished_patterns = 0
    def resolve(seq,P):
        nonlocal leaves,extra_wide,nodes
        leaves += 1
        L = tuple(l for l,c in seq)
        short = [i for i,l in enumerate(L) if l<m]
        free = short[1:]  # horizontal translation by a multiple of 3
        checks = [[] for _ in range(len(free)+1)]
        for k,w,tri in residual_profiles(seq):
            if sum(j*(p%n) for j,p in zip(k,P))%n:
                continue
            bx = sum(j*(p//n) for j,p in zip(k,P))
            assert bx%3==0
            if w>=m-1:
                extra_wide += 1
                return
            coeff = [k[i]%m for i in free]
            depth = max((i+1 for i,t in enumerate(coeff) if t),default=0)
            checks[depth].append((tri+bx//3,w,coeff[:depth]))
        def rec(vals):
            nonlocal nodes
            nodes += 1
            if nodes%4096==0 and monotonic()>deadline:
                raise TimeoutError
            for base,w,co in checks[len(vals)]:
                if (-base-sum(j*u for j,u in zip(co,vals)))%m<=w:
                    return
            if len(vals)<len(free):
                for u in range(m):
                    rec(vals+(u,))
                return
            U = [0]*7
            for i,u in zip(free,vals):
                U[i]=u
            z = direct(P,L,U)
            assert z==0
            print("COUNTEREXAMPLE n, runs (a,h,L), direct number of zero sums:",
                  n,[(p//n+3*u,p%n,l) for p,l,u in zip(P,L,U)],z,flush=True)
            raise Hit
        rec(())

    try:
        # Translate/negate heights mod 3. For each remaining height-tag
        # pattern, x -> +/-x + b*y + c acts transitively on the 18
        # horizontal-tag assignments making the three tags noncollinear.
        for T in ((0,0,1),(0,1,0),(0,1,1),(0,1,2)):
            R = (0,0,1) if T[0]!=T[1] else (0,1,0)
            def dfs(tree,seq,P,a,b,w):
                nonlocal calls
                i = len(P)
                for (l,c),child in tree.items():
                    heights = range(T[c],n,3) if i else (T[c],)
                    for h in heights:
                        p = R[c]*n+h
                        if p in P:
                            continue
                        if i==1:
                            h0 = P[0]%n
                            if any((h0+u*(h-h0))%n<h for u in units):
                                continue
                        if i>=3 and seq[-1]==(l,c) and p<P[-1]:
                            continue
                        calls += 1
                        if calls%8192==0 and monotonic()>deadline:
                            raise TimeoutError
                        ops,(anymask,halfmask,heavymask) = data(p,l)
                        if (w&anymask) or (b&halfmask) or (a&heavymask):
                            continue
                        SS,PP = seq+((l,c),),P+(p,)
                        if child:
                            dfs(child,SS,PP,*append(a,b,w,ops))
                        else:
                            resolve(SS,PP)
            dfs(trie,(),(),1,0,0)
            finished_patterns += 1
        print("COMPLETE n",n,"capacity shapes",shapes,"distinct-cell tagged layouts",raw,
              "visited prefixes",calls,"residual leaves",leaves,"extra wide",extra_wide,
              "offset nodes",nodes,"survivors 0",flush=True)
        return True
    except TimeoutError:
        print("PARTIAL n",n,"completed tag patterns",finished_patterns,"of 4",
              "visited prefixes",calls,"residual leaves",leaves,"extra wide",extra_wide,
              "offset nodes",nodes,flush=True)
    except Hit:
        pass
    return False

end = monotonic()+245
for n in (9,15,21,27,33,39,45):
    if monotonic()>end or not tagged322(n,end):
        break
```
