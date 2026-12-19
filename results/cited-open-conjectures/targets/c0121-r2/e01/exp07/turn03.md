```python
from collections import Counter
from functools import lru_cache
from math import comb
from random import Random
from time import monotonic

# High and unequal powers, including interior K. Sample fixed exponents, but
# sum EVERY allocation and compute EVERY z coefficient for each sampled slice.
rng = Random(710038)
start = monotonic()
stats = Counter()
by_K = {}
first_weak = None

@lru_cache(None)
def row(n):
    return tuple(comb(n,i) for i in range(n+1))

def allocations(x,y,h,B,K):
    A = Counter()
    for i in range(max(0,K-y-h),min(K,x)+1):
        for j in range(max(0,K-i-h),min(K-i,y)+1):
            k = K-i-j
            A[i+B*k,j+B*k] += row(x)[i]*row(y)[j]*row(h)[k]
    assert sum(A.values()) == comb(x+y+h,K)
    return A

def targets(l,n,K,ks):
    pts = set()
    for it in range(34):
        k = rng.choice(ks)
        def pick(N):
            if it < 9:
                return rng.choice((0,N))
            if it < 17:
                return rng.choice((0,min(1,N),max(0,N-1),N))
            if it < 25:
                return rng.randrange(N+1)
            return rng.randrange(N//3, 2*N//3+1)
        u,v,s = pick(K-k),pick(k),pick(l)
        t = pick(u)
        a = pick(l-s+n-v)
        pts.add((a-l-u,s+t-l-n+v))
    # Also sample midpoints between occupied exponents. These need not occur
    # for the same allocation that supplied either endpoint.
    orig = sorted(pts)
    for it in range(6):
        (i,j),(m,p) = rng.choices(orig,k=2)
        pts.add(((i+m)//2,(j+p)//2))
    return sorted(pts)

def half_vectors(l,n,K,ks,pts,W):
    # For c=1, S=(a+b+1)/(ab), U=(a+1)/b.
    # After k second terms at B, the half polynomial is
    # S^l U^n (1+z(b+1)/a)^(K-k) (1+z/U)^k.
    # With u and v z's chosen in those two factors respectively, extract
    # [a^i b^j] S^l U^(n-v) ((b+1)/a)^u by a single sum over s.
    ks = sorted(ks)
    pairs = sorted({(u,v) for k in ks for v in range(k+1)
                    for u in range(K-k+1)})
    index = {p:t for t,p in enumerate(pairs)}
    weights = {k:[(u+v,index[u,v],row(K-k)[u]*row(k)[v])
                  for v in range(k+1) for u in range(K-k+1)] for k in ks}
    out = {}
    Rl = row(l)
    for i,j in pts:
        vals = []
        for u,v in pairs:
            N = l+n-v
            b = j+N
            a = i+l+u
            lo,hi = max(0,b-u),min(l,b,N-a)
            val = 0
            if a>=0 and lo<=hi:
                Ru = row(u)
                val = sum(Rl[s]*Ru[b-s]*row(N-s)[a] for s in range(lo,hi+1))
            vals.append(val)
        vec = {}
        for k in ks:
            coeff = [0]*(K+1)
            for t,idx,w in weights[k]:
                coeff[t] += w*vals[idx]
            vec[k] = sum(c << (W*t) for t,c in enumerate(coeff) if c)
        out[i,j] = vec
    return out

def check(l,r,x,y,h,diag,K):
    global first_weak
    D = x+y+h
    B = int(diag==38)
    nL,nR = x+B*h,y+B*h
    A = allocations(x,y,h,B,K)
    kl,kr = sorted({i for i,j in A}),sorted({j for i,j in A})
    # Total coefficient mass at this K bounds every digit of every final
    # convolution. All summands are nonnegative, so there is no carry.
    mass = 3**(l+r+2*K)*sum(w*2**(nL+nR-i-j) for (i,j),w in A.items())
    W = mass.bit_length()
    mask = (1<<W)-1
    L = half_vectors(l,nL,K,kl,targets(l,nL,K,kl),W)
    R = half_vectors(r,nR,K,kr,targets(r,nR,K,kr),W)
    byj = {j:[(i,w) for (i,jj),w in A.items() if jj==j] for j in kr}
    st = Counter()
    for (i,j),Lv in L.items():
        P = {s:sum(w*Lv[k] for k,w in byj[s]) for s in kr}
        P = [(s,c) for s,c in P.items() if c]
        for (m,n),Rv in R.items():
            code = sum(c*Rv[s] for s,c in P if Rv[s])
            st["sampled"] += 1
            if not code:
                continue
            seq = []
            while code:
                seq.append(code & mask)
                code >>= W
            assert len(seq)<=2*K+1
            assert seq[0] == comb(D,K)*(Lv[kl[0]] & mask)*(Rv[kr[0]] & mask)
            st["nonzero"] += 1
            def witness(t):
                return {"powers_13_68_36_18_diag":(l,r,x,y,h),"diag":diag,
                        "K":K,"fixed_abcdef":(i,j,-l-K-i-j,m,n,-r-K-m-n),
                        "q":t-D,"first_q":-D,"coefficients":seq}
            down = False
            for t,(a,b) in enumerate(zip(seq,seq[1:])):
                if down and b>a:
                    print("UNIMODALITY FAILURE",witness(t),flush=True)
                    raise SystemExit
                down |= a>b
            for t,(a,b,c) in enumerate(zip(seq,seq[1:],seq[2:]),1):
                if not a*c:
                    continue
                ac,bb = a*c,b*b
                st["positive-neighbor tests"] += 1
                if bb<ac:
                    print("LC FAILURE",witness(t),flush=True)
                    raise SystemExit
                if bb*t*(2*K-t)<ac*(t+1)*(2*K-t+1):
                    st["below binomial margin"] += 1
                    if first_weak is None:
                        first_weak = witness(t)
    st["parameter/K cases"] = 1
    stats.update(st)
    by_K.setdefault(K,Counter()).update(st)

families = [(0,0,1,14,2),(4,1,2,13,1),(3,7,2,9,3),
            (0,0,3,11,17),(2,13,1,17,5),(21,1,16,2,7),
            (7,9,12,11,8),(1,0,1,2,36),(5,5,21,24,0),
            (0,17,1,52,3),(13,2,2,3,47),(8,11,21,26,15),
            (7,37,51,2,8),(29,3,4,43,9),(0,0,1,64,1)]
todo = []
for l,r,x,y,h in families:
    D=x+y+h
    ks=[D//2,3,D-2,D//4,3*D//4,D]
    for b,K in enumerate(dict.fromkeys(ks)):
        for diag in ((16,38) if h else (16,)):
            todo.append((b,l,r,x,y,h,diag,K))
# Larger total cross-power at small and intermediate K.
for pars in [(35,3,1,160,6),(2,51,125,1,13),(17,11,41,57,38)]:
    for diag in (16,38):
        for b,K in enumerate((2,9,23)):
            todo.append((b,*pars,diag,K))
todo.sort()
for case,(_,l,r,x,y,h,diag,K) in enumerate(todo,1):
    if monotonic()-start>235:
        break
    check(l,r,x,y,h,diag,K)
    if case%24==0:
        print("completed",case,"/",len(todo),"elapsed",round(monotonic()-start,1),
              "nonzero",stats["nonzero"],flush=True)
print("totals",dict(stats),"planned cases",len(todo),"elapsed",round(monotonic()-start,1))
print("nonzero slice counts by K:",[(K,s["nonzero"]) for K,s in sorted(by_K.items())])
print("first below binomial margin:",first_weak)
```
