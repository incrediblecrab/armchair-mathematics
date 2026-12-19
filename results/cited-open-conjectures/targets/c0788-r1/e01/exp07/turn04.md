```python
from itertools import combinations, product
from functools import lru_cache
from math import comb, gcd
from time import monotonic
import numpy as np

def eight(n, corners, deadline):
    m = n//3
    c,e = divmod(2*n-1,8)
    N = 3*n
    assert n==3*m and m%2 and 0<e<8 and c+1<=m and 2*(c-1)>=m-1
    # Search all eight equally truncated runs first. Only if they survive
    # do we assign the e longer runs, in every possible way.
    cap = (1<<((n+1)*N))-1
    ym = [((1<<(n-y))-1)*(cap//((1<<n)-1)) for y in range(n)]
    xm = [((1<<(N-s*n))-1)*(cap//((1<<N)-1)) for s in range(3)]

    @lru_cache(None)
    def data(p,l):
        r,h = divmod(p,n)
        ops = []
        anym = partm = widem = 0
        for j in range(1,l+1):
            y,s = j*h%n,j*r%3
            width = j*(l-j)
            bit = 1<<((n-j)*N+(-s%3)*n+(-y%n))
            anym |= bit
            if width:
                partm |= bit
            if width>=m-1:
                widem |= bit
            ops.append((y,s,j*N,width))
        return (anym,partm,widem),ops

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

    def blocked(D,masks):
        a,b,w = D
        anym,partm,widem = masks
        return (w&anym) or (b&partm) or (a&widem)

    def advance(D,ops):
        a,b,w = aa,bb,ww = D
        for y,s,off,width in ops:
            sa = shift(a,y,s,off)
            aa |= sa
            if width:
                bb |= sa
                ww |= sa if width>=m-1 else shift(b,y,s,off)
            else:
                bb |= shift(b,y,s,off)
                ww |= shift(w,y,s,off)
        return aa,bb,ww

    @lru_cache(None)
    def narrow(L):
        # Because two partial runs already have W >= m-1.
        out = []
        for mid in range(-1,8):
            for k in product(*[range(1,l) if i==mid else (0,l) for i,l in enumerate(L)]):
                if sum(k)==n:
                    w = sum(j*(l-j) for j,l in zip(k,L))
                    if w<m-1:
                        out.append((k,w,sum(j*(j-1)//2 for j in k)))
        return out

    def direct(P,L,U):
        pts = [((p//n+3*(u+j))%n,p%n) for p,l,u in zip(P,L,U) for j in range(l)]
        assert len(pts)==len(set(pts))==2*n-1
        dp = np.zeros((n+1,n,n),dtype=object)
        dp[0,0,0] = 1
        for x,y in pts:
            dp[1:] += np.roll(dp[:-1],(x,y),axis=(1,2))
        return int(dp[n,0,0])

    class Hit(Exception):
        pass
    calls = base_leaves = upgraded = narrow_leaves = offset_nodes = 0
    def resolve(P):
        nonlocal base_leaves,upgraded,narrow_leaves,offset_nodes
        base_leaves += 1
        for E in combinations(range(8),e):
            if monotonic()>deadline:
                raise TimeoutError
            L = tuple(c+(i in E) for i in range(8))
            upgraded += 1
            D = (1,0,0)
            for p,l in zip(P,L):
                masks,ops = data(p,l)
                if blocked(D,masks):
                    break
                D = advance(D,ops)
            else:
                narrow_leaves += 1
                free = [i for i,l in enumerate(L) if l<m][1:]
                checks = [[] for _ in range(len(free)+1)]
                for k,w,tri in narrow(L):
                    if sum(j*(p%n) for j,p in zip(k,P))%n:
                        continue
                    bx = sum(j*(p//n) for j,p in zip(k,P))
                    if bx%3:
                        continue
                    co = [k[i]%m for i in free]
                    depth = max((i+1 for i,t in enumerate(co) if t),default=0)
                    checks[depth].append((tri+bx//3,w,co[:depth]))
                def back(vals):
                    nonlocal offset_nodes
                    offset_nodes += 1
                    if offset_nodes%8192==0 and monotonic()>deadline:
                        raise TimeoutError
                    for base,w,co in checks[len(vals)]:
                        if (-base-sum(j*u for j,u in zip(co,vals)))%m<=w:
                            return
                    if len(vals)<len(free):
                        for u in range(m):
                            back(vals+(u,))
                    else:
                        U = [0]*8
                        for i,u in zip(free,vals):
                            U[i]=u
                        z = direct(P,L,U)
                        assert z==0
                        print("COUNTEREXAMPLE n, runs (a,h,L), direct count:",n,
                              [(p//n+3*u,p%n,l) for p,l,u in zip(P,L,U)],z,flush=True)
                        raise Hit
                back(())

    base = [data(p,c) for p in range(N)]
    def test(D,p):
        nonlocal calls
        calls += 1
        if calls%8192==0 and monotonic()>deadline:
            raise TimeoutError
        return not blocked(D,base[p][0])

    mode = "double-corner" if corners else "unrestricted tags"
    try:
        if corners:
            # Four corners = a nondegenerate parallelogram in F_3^2.
            # Center it at zero. Its diagonals are two of four directions.
            # The affine tag action preserving horizontal direction has two
            # orbits: one horizontal diagonal, or neither diagonal horizontal.
            # Its action lifts via x -> +/-x + b*y and y -> +/-y.
            units = [u for u in range(1,n,3) if gcd(u,n)==1]
            for tags in (((1,0),(2,0),(0,1),(0,2)),
                         ((0,1),(0,2),(1,1),(2,2))):
                cells = [tuple(r*n+h for h in range(t,n,3)) for r,t in tags]
                p0 = cells[0][0]
                h0 = p0%n
                D0 = advance((1,0,0),base[p0][1])
                def dfs(P,D):
                    i = len(P)
                    for p in cells[i//2]:
                        if i%2 and p<=P[-1]:
                            continue
                        if i==1 and any((h0+u*(p%n-h0))%n<p%n for u in units):
                            continue
                        if test(D,p):
                            if i==7:
                                resolve(P+(p,))
                            else:
                                dfs(P+(p,),advance(D,base[p][1]))
                dfs((p0,),D0)
            raw = 54*comb(m,2)**4*comb(8,e)
        else:
            # Normalize one cell to zero, then pin a representative of the
            # first occupied nonzero orbit. All capacities are assigned later.
            units = [u for u in range(1,n) if gcd(u,n)==1]
            unseen = set(range(1,N))
            orbs = []
            while unseen:
                root = min(unseen)
                orb,todo = {root},[root]
                while todo:
                    r,h = divmod(todo.pop(),n)
                    images = [(-r%3,h),((r+h)%3,h),(r,(h+m*r)%n)]
                    images.extend((r,u*h%n) for u in units)
                    for s,z in images:
                        q = s*n+z
                        if q not in orb:
                            orb.add(q)
                            todo.append(q)
                unseen -= orb
                orbs.append(sorted(orb))
            orbs.sort(key=lambda o:(-len(o),o[0]))
            D0 = advance((1,0,0),base[0][1])
            for t,orb in enumerate(orbs):
                p1 = orb[0]
                rest = orb[1:]+[p for later in orbs[t+1:] for p in later]
                def dfs(P,D,start):
                    need = 8-len(P)
                    for i in range(start,len(rest)-need+1):
                        p = rest[i]
                        if test(D,p):
                            if need==1:
                                resolve(P+(p,))
                            else:
                                dfs(P+(p,),advance(D,base[p][1]),i+1)
                dfs((0,p1),advance(D0,base[p1][1]),0)
            raw = comb(N,8)*comb(8,e)
        print("COMPLETE",mode,"n",n,"min length",c,"long runs",e,
              "unreduced support/length layouts",raw,"prefixes",calls,
              "base leaves / upgrades / narrow leaves / offset nodes",
              (base_leaves,upgraded,narrow_leaves,offset_nodes),"survivors 0",flush=True)
        return True
    except TimeoutError:
        print("PARTIAL",mode,"n",n,"prefixes",calls,
              "base leaves / upgrades / narrow leaves / offset nodes",
              (base_leaves,upgraded,narrow_leaves,offset_nodes),flush=True)
        return False

end = monotonic()+245
try:
    for mode in (True,False):
        for n in (9,15,21,27,33,39,45):
            if monotonic()>end or not eight(n,mode,end):
                break
except Exception as exc:
    if type(exc).__name__!="Hit":
        raise
```
