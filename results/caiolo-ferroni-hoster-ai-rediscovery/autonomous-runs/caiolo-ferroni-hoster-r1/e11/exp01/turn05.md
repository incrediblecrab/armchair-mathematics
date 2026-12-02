```python
from array import array
from collections import Counter
from functools import cache
from math import comb
from time import monotonic
import sympy as sp

def experiment(r):
    start = monotonic()
    s = r-1
    full = (1 << r)-1

    def rot(d,j):
        return ((d << j) | (d >> (r-j))) & full

    def subs(d):
        t = d
        while True:
            yield t
            if not t:
                break
            t = (t-1) & d

    orbit = [[rot(p,j) for j in range(r)] for p in (11,13)]
    rep = [min(rot(d,j) for j in range(r)) for d in range(full+1)]
    tops = sorted(set(rep), key=lambda d: (d.bit_count(),d))
    inside = [tuple(sum(not (p & ~d) for p in orb) for orb in orbit)
              for d in range(full+1)]
    isolated = []
    for d in range(full+1):
        covered = 0
        for orb in orbit:
            for p in orb:
                if not p & ~d:
                    covered |= p
        isolated.append(d ^ covered)
    tern = [0]*(full+1)
    for d in range(1,full+1):
        bit = d & -d
        tern[d] = tern[d-bit] + 3**(bit.bit_length()-1)

    # For S<=D let K count strict-Hall subsets and L count subsets spanning
    # D\S, using triples inside D but not S, projected away from S.
    # (1+y)^(n(D)-n(S)) = sum_T L(S,T) K(T,D). Indeed choose the largest
    # maximizer T of |selected triples internal to T| - |T\S|. Supermodularity
    # gives uniqueness; inside T the row-side Hall inequalities give spanning,
    # and outside T every nonempty row subset has strictly fewer internal edges.
    # Off diagonal, deg K < |D\S| and L is divisible by y^|D\S|.
    pair = array("I",[0])*(3**r)
    profiles = [None]
    profile_id = {}
    rowtypes = []
    row_id = {}
    row_of = {}
    for d in tops:
        local = {d:0}
        entries = Counter()
        for S in subs(d):
            if S == d:
                continue
            delta = d ^ S
            a,b = (inside[d][i]-inside[S][i] for i in (0,1))
            cnt = Counter()
            if a or b:
                sub = (delta-1) & delta
                while sub:
                    T = S | sub
                    if not sub & isolated[T]:
                        # Otherwise L(S,T) vanishes for lack of a row neighbor.
                        cnt[pair[tern[S]+tern[T]],local[T]] += 1
                    sub = (sub-1) & delta
            h = delta.bit_count() if a or b else 1
            key = (h,a,b,tuple(sorted((i,j,m) for (i,j),m in cnt.items())))
            p = profile_id.get(key)
            if p is None:
                p = profile_id[key] = len(profiles)
                profiles.append(key)
            local[S] = p
            entries[row_of[rep[S]],p] += 1

        key = (d.bit_count(),tuple(sorted((i,p,m) for (i,p),m in entries.items())))
        if key not in row_id:
            row_id[key] = len(rowtypes)
            rowtypes.append(key)
        row_of[d] = row_id[key]
        seen = set()
        for j in range(r):
            D = rot(d,j)
            if D not in seen:
                seen.add(D)
                t = tern[D]
                for S,p in local.items():
                    pair[t+tern[rot(S,j)]] = p
    del pair
    print("rank",r,"interval profiles",len(profiles),"restriction core types",len(rowtypes),
          "setup seconds",round(monotonic()-start,2),flush=True)

    def evaluate(u,v):
        # Pack y-polynomials modulo y^r. Each low digit counts subsets of
        # at most r-1 elements, so the binomial bound prevents carry.
        N = r*(u+v)
        bits = 1+comb(N,min(s,N//2)).bit_length()
        Q = 1 << bits
        cut = [(1 << (h*bits))-1 for h in range(r+1)]
        mask = cut[r]
        pw = [pow(1+Q,n,mask+1) for n in range(N+1)]
        L,K = [1],[1]
        kd = [[(0,1)]]
        for h,a,b,terms in profiles[1:]:
            w = (pw[a*u+b*v]-sum(m*L[i]*K[j] for i,j,m in terms)) & mask
            k = w & cut[h]
            K.append(k)
            L.append(w-k)
            di = []
            j = 0
            while k:
                if k & (Q-1):
                    di.append((j,k & (Q-1)))
                k >>= bits
                j += 1
            kd.append(di)

        # H* coefficients are < (4*(N+r))^r: use Theorem 4.9, flag h<=f,
        # and at most (N+r)^r maximal chains. Thus evaluating the exact
        # incidence recurrence at this power of two retains every coefficient.
        xb = (4*(N+r)).bit_length()*r+1
        X = 1 << xb
        A = [(-1)**(h+1)*sum(X**j for j in range(h+1)) for h in range(r+1)]
        Hlast = [(-1)**(h+1)*sum(X**j for j in range(h)) for h in range(r+1)]
        F = []
        for i,(d,entries) in enumerate(rowtypes):
            hist = Counter()
            hist[i,0] = 1
            for j,p,m in entries:
                for k,vk in kd[p]:
                    hist[j,k] += m*vk
            F.append([])
            for q in range(1 if d == r else r-d):
                n = d+q
                if n == 0:
                    F[i].append(1)
                    continue
                sums = [0]*(n+1)
                for (j,k),mult in hist.items():
                    h0 = n-rowtypes[j][0]-k
                    for ell in range(q+1):
                        h = h0-ell
                        if h:
                            sums[h] += mult*comb(q,ell)*F[j][k+ell]
                W = Hlast if d == r else A
                P = sum(sums[h]*W[h] for h in range(1,n+1))
                if d == r:
                    H = [(P >> (j*xb)) & (X-1) for j in range(r)]
                    assert P >> (r*xb) == 0 and H == H[::-1]
                    G = []
                    for j in range(s//2+1):
                        g = H[j]
                        G.append(g)
                        for k in range(s-2*j+1):
                            H[j+k] -= g*comb(s-2*j,k)
                    assert not any(H)
                    return tuple(G)
                F[i].append(P)

    nodes = [(u,n-u) for n in range(s+1) for u in range(n+1)]
    val = {}
    for u,v in nodes:
        if u <= v:
            val[u,v] = val[v,u] = evaluate(u,v)
    C = {(a,b):tuple(sum((-1)**(a-i+b-j)*comb(a,i)*comb(b,j)*val[i,j][k]
                         for i in range(a+1) for j in range(b+1))
                     for k in range(s//2+1)) for a,b in nodes}
    for u,v in [(s,3),(5,s+1)]:
        assert evaluate(u,v) == tuple(sum(comb(u,a)*comb(v,b)*c[k]
                                          for (a,b),c in C.items()) for k in range(s//2+1))
    if r == 9:
        assert val[1,1] == (618364,158341667,2468728320,5292248912,934170172)
        assert C[4,4] == (23719392,5858689824,89445827232,188664043968,32851357920)

    z = sp.Symbol("z")
    B = sp.Poly(sum(c*(-z)**j for j,c in enumerate(C[0,0])),z)
    intervals = B.intervals(eps=sp.Rational(1,2**80))
    assert len(intervals) == s//2 and all(m == 1 and l > 0 for (l,h),m in intervals)
    nonbool = {ab:c for ab,c in C.items() if ab != (0,0) and any(c)}
    for bits in (16,24,32,48,64):
        den = 1 << bits
        boxes = [(int(sp.floor(l*den)),int(sp.ceiling(h*den))) for (l,h),m in intervals]
        bounds = []
        for j,(lo,hi) in enumerate(boxes):
            row = []
            for ab,c in nonbool.items():
                co = [(-1)**(j+i)*v*den**(len(c)-1-i) for i,v in enumerate(c)]
                low = sum(min(a*lo**i,a*hi**i) for i,a in enumerate(co))
                high = sum(max(a*lo**i,a*hi**i) for i,a in enumerate(co))
                row.append((ab,low,high))
            bounds.append(row)
        if all(l>0 or h<0 for row in bounds for _,l,h in row):
            break
    assert all(hi < lo for (_,hi),(lo,_) in zip(boxes,boxes[1:]))
    bad = [(j+1,ab) for j,row in enumerate(bounds) for ab,l,h in row if l<=0]
    print("r",r,"B",C[0,0],"G(1,1)",val[1,1],"non-Boolean count",len(nonbool),
          "min leading",min(c[-1] for c in nonbool.values()),"den",den,"boxes",boxes,
          "scaled signed minima",[min(l for _,l,h in row) for row in bounds],
          "bad",bad,"seconds",round(monotonic()-start,2),flush=True)

for r in (9,10,11,12):
    experiment(r)
```
