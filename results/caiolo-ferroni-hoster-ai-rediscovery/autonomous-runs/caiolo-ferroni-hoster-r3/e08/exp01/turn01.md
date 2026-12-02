```python
from itertools import product, combinations
from collections import Counter
from math import gcd, prod, comb
from fractions import Fraction

def points(q, k):
    return [(0,)*i + (1,) + t for i in range(k)
            for t in product(range(q), repeat=k-i-1)]

def geometry(q):
    P = points(q, 4)
    index = {v: i for i, v in enumerate(P)}
    def span(rows):
        mask = 0
        for c in points(q, len(rows)):
            v = tuple(sum(a*b for a, b in zip(c, col)) % q for col in zip(*rows))
            u = pow(next(a for a in v if a), -1, q)
            mask |= 1 << index[tuple(a*u % q for a in v)]
        return mask
    subs, rk = [], []
    for k in range(5):
        for piv in combinations(range(4), k):
            free = [(i,j) for i in range(k) for j in range(piv[i]+1,4) if j not in piv]
            for t in product(range(q), repeat=len(free)):
                rows = [[int(j == p) for j in range(4)] for p in piv]
                for (i,j), v in zip(free,t):
                    rows[i][j] = v
                subs.append(span(rows))
                rk.append(k)
    e = [tuple(int(i==j) for i in range(4)) for j in range(4)]
    D, L, R, A = [span([e[i],e[j]]) for i,j in [(0,1),(0,2),(1,3),(2,3)]]
    C = span([(1,0,1,0),(0,1,0,1)])
    cross = 1 << index[(1,1,1,1)]
    dim = {(q**i-1)//(q-1):i for i in range(5)}
    ds = [dim[(s&D).bit_count()] for s in subs]
    below = [[j for j in range(i) if not (subs[j] & ~s)] for i,s in enumerate(subs)]
    assert len(set(subs)) == len(subs) and subs[-1] == (1<<len(P))-1
    return P,subs,rk,ds,below,D,L|R,A,C,cross

def core_types(q, geo):
    P,subs,rk,ds,below,D,LR,A,C,cross = geo
    full = subs[-1]
    anchor = D|LR|A|cross
    if q == 2:
        cores = [D]
        for j in range(len(P)):
            if not (D>>j)&1:
                cores += [K|(1<<j) for K in cores]
        assert len(cores) == 4096
    else:
        fixed = D|LR
        seeds = {fixed, fixed|A, fixed|C, fixed|A|C, anchor, full}
        cores = sorted(seeds | {K^(1<<j) for K in seeds
                                for j in range(len(P)) if not (fixed>>j)&1})
    idmap, types = {}, []
    memo = [{} for s in subs]
    freq, rep = Counter(), {}
    anchor_id = None
    for K in cores:
        seen = set()
        ids = [-1]*len(subs)
        for i,s in enumerate(subs):
            Y = K&s
            if Y in seen:
                continue
            # The first subspace with this trace is the span of the trace.
            seen.add(Y)
            u = memo[i].get(Y)
            if u is None:
                low = Counter(ids[j] for j in below[i] if ids[j] != -1)
                key = (rk[i],ds[i],tuple(sorted(low.items())))
                u = idmap.get(key)
                if u is None:
                    u = idmap[key] = len(types)
                    types.append(key)
                memo[i][Y] = u
            ids[i] = u
        u = ids[-1]
        if u != -1:
            freq[u] += 1
            rep.setdefault(u,K)
            if K == anchor:
                anchor_id = u
    assert anchor_id is not None
    if q == 2:
        assert sum(freq.values()) == 4050
    return types,freq,rep,anchor_id,len(cores)

def all_H(q, types, targets):
    # i=dim(W)-dim(W intersect D). The state rank is k+i.
    imax, rmax = 14, 18
    gauss = [[1]]
    for i in range(1,imax+1):
        a = gauss[-1]
        gauss.append([1]+[a[j-1]+q**j*a[j] for j in range(1,i)]+[1])
    # At x=1 each augmented coefficient is bounded by 2^r times the
    # number of complete ambient flags (Theorem 4.9 and the EL-labeling).
    bits = ((1<<rmax)*prod((q**i-1)//(q-1) for i in range(1,rmax+1))).bit_length()+1
    base = 1<<bits
    cs, result = [], {}
    for u,(k,d,lo) in enumerate(types):
        row = []
        cs.append(row)
        for i in range(imax+1):
            n = k+i
            if n == 0:
                row.append(1)
                continue
            y = z = 0
            for v,m in (*lo,(u,1)):
                l,e,_ = types[v]
                for j in range(i+1-(u==v)):
                    lag = n-l-j
                    a = cs[v][j] * (m*gauss[i][j]*q**((d-e)*j))
                    if lag % 2 == 0:
                        a = -a
                    y += a
                    z += a << (bits*lag)
            # c_X=(A^{-1})_{0X}. For a lower state of gap t the
            # contributions to c_X and H_X differ only in degree t.
            c, rem = divmod((z<<bits)-y,base-1)
            assert rem == 0 and c >= 0
            row.append(c)
            if u in targets and i >= 3:
                packed, rem = divmod(z-y,base-1)
                assert rem == 0 and packed > 0
                H = []
                for _ in range(n):
                    H.append(packed & (base-1))
                    packed >>= bits
                assert not packed and H == H[::-1] and H[0] > 0
                result[u,i+2] = tuple(H)
    return result

def primitive(p):
    while p and not p[-1]:
        p.pop()
    g = gcd(*p)
    return [v//g for v in p] if g>1 else p

def negrem(p,b):
    a = p[:]
    while len(a)>=len(b):
        k = len(a)-len(b)
        g = gcd(a[-1],b[-1])
        m, t = abs(b[-1])//g, (a[-1]//g)*(1 if b[-1]>0 else -1)
        a = [m*v for v in a]
        for j,v in enumerate(b):
            a[k+j] -= t*v
        a = primitive(a)
    return [-v for v in a]

def sturm(H):
    p = list(H)
    zeros = 0
    while p and not p[0]:
        zeros += 1
        p.pop(0)
    assert p
    def chain(p):
        p = primitive(p)
        S = [p]
        b = primitive([i*p[i] for i in range(1,len(p))])
        while b:
            S.append(b)
            b = negrem(S[-2],b)
        return S
    S = chain(p)
    if len(S[-1]) > 1:
        import sympy as sp
        x = sp.Symbol("x")
        sf = sp.Poly.from_list(p[::-1],x,domain=sp.ZZ).sqf_part()
        S = chain(list(map(int,sf.all_coeffs()[::-1])))
    def variations(a):
        s = [v>0 for v in a if v]
        return sum(i!=j for i,j in zip(s,s[1:]))
    vminus = variations([s[-1]*(-1)**(len(s)-1) for s in S])
    vzero = variations([s[0] for s in S])
    vplus = variations([s[-1] for s in S])
    return len(H)-1,zeros,len(S[0])-1+int(zeros>0),vminus,vzero,vplus

def gamma(H):
    n = len(H)-1
    g = []
    for i in range(n//2+1):
        g.append(H[i]-sum(a*comb(n-2*j,i-j) for j,a in enumerate(g)))
    assert all(H[i] == sum(a*comb(n-2*j,i-j) for j,a in enumerate(g)
                            if 0<=i-j<=n-2*j) for i in range(n+1))
    return tuple(g)

def sign_at_minus(g,t):
    a,b = t.numerator,t.denominator
    v,den = g[-1],1
    for c in reversed(g[:-1]):
        den *= b
        v = -a*v + den*c
    return (v>0)-(v<0)

def cuts(gs):
    grid = sorted({Fraction(a,b) for b in range(1,33) for a in range(1,65)}
                  | {Fraction(2)**k for k in range(-16,17)})
    bands, wanted = [], -1
    for x in grid:
        s = {sign_at_minus(g,x) for g in gs}
        if s == {wanted}:
            bands.append([x])
            wanted *= -1
        elif bands and s == {-wanted}:
            bands[-1].append(x)
    return [str(-min(b,key=lambda t:(t.numerator+t.denominator,t.denominator)))
            for b in bands[:3]]

all_quartics = set()
for q in (2,3,5):
    geo = geometry(q)
    types,freq,rep,anchor,ncores = core_types(q,geo)
    print("q, ambient core subspaces, enumerated, spanning, top profiles:",
          q,len(geo[1]),ncores,sum(freq.values()),len(freq),flush=True)
    pol = all_H(q,types,freq)
    counts, certs = Counter(), {}
    for (u,h),H in pol.items():
        cert = certs.get(H)
        if cert is None:
            cert = certs[H] = sturm(H)
        deg,zero,sf,vm,v0,vp = cert
        counts[h,cert] += freq[u]
        if vm-v0+int(zero>0) != sf:
            K = rep[u]
            print("DEFICIT q,h,K,H ascending,Sturm:",q,h,
                  [v for j,v in enumerate(geo[0]) if K>>j&1],H,cert,flush=True)
            raise SystemExit
    gs = {gamma(pol[u,7]) for u in freq}
    all_quartics |= gs
    print("h: (degree, zero multiplicity, square-free degree, V-, V0, V+), labelled count")
    for key,count in sorted(counts.items()):
        print(key,count)
    print("distinct H across heights:",len(certs),
          "rank-nine distinct gamma:",len(gs),"rank-nine cuts:",cuts(gs))
    H = pol[anchor,7]
    print("anchor H ascending to center:",H[:5],"gamma:",gamma(H),
          "Sturm:",certs[H],flush=True)
print("combined rank-nine rational cuts (0 toward -infinity):",cuts(all_quartics))
```
