```python
from math import comb, gcd
from collections import Counter
from itertools import combinations_with_replacement

J = 17
fields = (2, 3, 8, 64)

def primitive(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    c = gcd(*p)
    return [v // c for v in p] if c > 1 else p

def sturm_chain(p):
    seq = [primitive(p)]
    if len(p) == 1:
        return seq
    seq.append(primitive([i*p[i] for i in range(1, len(p))]))
    while len(seq[-1]) > 1:
        a, b = seq[-2][:], seq[-1]
        if b[-1] < 0:
            b = [-v for v in b]
        while len(a) >= len(b):
            shift = len(a) - len(b)
            c = gcd(a[-1], b[-1])
            u, v = b[-1] // c, a[-1] // c
            a = [u*t for t in a]
            for i, t in enumerate(b):
                a[shift+i] -= v*t
            while a and not a[-1]:
                a.pop()
        if not a:
            break
        seq.append(primitive([-t for t in a]))
    return seq

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def root_certificate(p):
    p = primitive(p)
    assert p
    degree = len(p)-1
    zero = 0
    while p[0] == 0:
        zero += 1
        p.pop(0)
    seq = sturm_chain(p)
    if len(seq[-1]) > 1:
        b = seq[-1]
        a = p[:]
        q = [0]*(len(a)-len(b)+1)
        for t in reversed(range(len(q))):
            q[t], rem = divmod(a[t+len(b)-1], b[-1])
            assert rem == 0
            for i, v in enumerate(b):
                a[t+i] -= q[t]*v
        assert not any(a)
        seq = sturm_chain(q)
        assert len(seq[-1]) == 1
    left = variations(s[-1]*(-1)**(len(s)-1) for s in seq)
    right = variations(s[0] for s in seq)
    return degree, len(seq[0])-1, zero, left, right

def gaussian(q):
    rows = [[1]]
    for n in range(1, 9):
        old = rows[-1]
        rows.append([1]+[old[i-1]+q**i*old[i] for i in range(1,n)]+[1])
    return rows

# Gamma coefficients of 1+x+...+x^d.
geom = [[(-1)**i*comb(d-i,i) for i in range(d//2+1)] for d in range(J+2)]

def transfer(sums, r, dual):
    # sums[j] = sum over proper rank-j flats of gamma((D^-1)_{0,F}).
    # dual=0 gives D^-1 at the new top; dual=1 gives D^-1 A.
    out = [0]*((r-dual)//2+1)
    for j in range(r):
        h = r-j
        sign = 1 if h%2 else -1
        for i, v in enumerate(sums[j]):
            if v:
                for t, w in enumerate(geom[h-dual]):
                    out[i+t] += sign*v*w
    return out

boolean = [[1]]
for j in range(1,J+1):
    boolean.append(transfer([[comb(j,i)*v for v in boolean[i]]
                             for i in range(j)], j, 0))

def expand(g, R):
    h = [0]*(R+1)
    for i, v in enumerate(g):
        for j in range(R-2*i+1):
            h[i+j] += v*comb(R-2*i,j)
    return h

def direct(f, k, r, low, sub, size):
    # Z[i,j] counts flats of type i below one fixed flat of type j.
    # Compression respects products: count the intermediate flat first.
    bt = [j for j in range(r) if low[f][j]]
    ot = [g for g,m in sub[f] if sum(g)+k < r and size[g]-sum(g) >= k]
    types = bt+ot+['top']
    ranks = bt+[sum(g)+k for g in ot]+[r]
    n = len(types)
    Z = [[0]*n for _ in types]
    for j,t in enumerate(types):
        Z[j][j] = 1
        if isinstance(t,int):
            for i,s in enumerate(bt):
                if s < t:
                    Z[i][j] = comb(t,s)
        else:
            F = f if t == 'top' else t
            mult = dict(sub[F])
            for i,s in enumerate(types[:j]):
                Z[i][j] = low[F][s] if isinstance(s,int) else mult.get(s,0)
    M = [[0]*n for _ in types]
    H = [[1]]
    for j in range(1,n):
        H.append([0]*ranks[j])
    for j in range(n):
        M[j][j] = 1
        for i in range(j):
            M[i][j] = -sum(M[i][l]*Z[l][j] for l in range(i,j))
        for i in range(j):
            if not Z[i][j]:
                continue
            h = ranks[j]-ranks[i]
            K = [0]*(h+1)
            for l in range(i,j+1):
                v = M[i][l]*Z[l][j]
                if v:
                    K[ranks[l]-ranks[i]] += (-1)**h*v
            assert sum(K) == 0
            coeff = 0
            for t in range(h):
                coeff -= K[t]  # coefficient of x^t in K/(x-1)
                for e,v in enumerate(H[i]):
                    H[j][e+t] += coeff*v
    flats = [sum(Z[i][-1] for i in range(n) if ranks[i]==j) for j in range(r+1)]
    return H[-1], flats

def search():
    hist, ordered = Counter(), Counter()
    sample = (3,2,3,3,2,7)
    for q,Q in combinations_with_replacement(fields,2):
        U,V = gaussian(q),gaussian(Q)
        types = [(a,b) for a in range(9) for b in range(9)]
        sub, size, span, lows = {}, {}, {}, {}
        for f in types:
            a,b = f
            size[f] = (q**a-1)//(q-1)+(Q**b-1)//(Q-1)
            sub[f] = [((u,v),U[a][u]*V[b][v])
                      for u in range(a+1) for v in range(b+1)]
            proper = sub[f][:-1]
            span[f] = [comb(size[f],j)-sum(m*span[g][j] for g,m in proper)
                       for j in range(J+1)]
            assert all(v >= 0 for v in span[f]) and not any(span[f][:a+b])
            bynull = [[0]*(J+1) for _ in range(6)]
            for g,m in sub[f]:
                h = sum(g)
                for j in range(h,min(J+1,h+6)):
                    bynull[j-h][j] += m*span[g][j]
            for d in range(1,6):
                bynull[d] = [x+y for x,y in zip(bynull[d],bynull[d-1])]
            lows[f] = bynull
        for k in range(1,7):
            low = {f:lows[f][k-1] for f in types}
            aug = {}
            for f in types:
                a,b = f
                h = a+b+k
                if size[f] < h:
                    continue
                sums = [[low[f][j]*v for v in boolean[j]] for j in range(J+1)]
                for g,m in sub[f][:-1]:
                    if g in aug:
                        row = sums[sum(g)+k]
                        for i,v in enumerate(aug[g]):
                            row[i] += m*v
                if h <= J:
                    aug[f] = transfer(sums,h,0)
                if min(a,b)<3 or (q==Q and a>b):
                    continue
                for r in range(7,min(h,J+1)+1):
                    params = (a,q,b,Q,k,r)
                    G = transfer(sums,r,1)
                    cert = root_certificate(G)
                    deg,sq,zero,vl,vr = cert
                    hist[r,cert] += 1
                    ordered[r] += 1 if (a,q)==(b,Q) else 2
                    failed = vl-vr != sq
                    if failed or params == sample:
                        H,flats = direct(f,k,r,low,sub,size)
                        assert H == expand(G,r-1)
                        hc = root_certificate(H)
                        print("CANDIDATE" if failed else "CHECKPOINT",
                              "(a,q,b,Q,k,r)",params,"flat counts",flats,
                              "gamma ascending",G,"gamma certificate",cert,
                              "defining-kernel H ascending",H,"H certificate",hc,flush=True)
                        if failed:
                            assert hc[3]-hc[4] < hc[1]
                            return
        print("completed fields",q,Q,flush=True)
    print("Certificate = (degree, square-free degree after removing zero, "
          "multiplicity at zero, V(-infinity), V(0)).")
    for r in sorted(ordered):
        print("rank",r,"ordered",ordered[r],"up to block swap",
              [(c,n) for (s,c),n in sorted(hist.items()) if s==r])
    print("TOTAL ordered",sum(ordered.values()),"up to block swap",sum(hist.values()),
          "counterexamples",0)

search()
```
