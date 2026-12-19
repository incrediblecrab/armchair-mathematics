```python
from fractions import Fraction as Q
from itertools import combinations
from math import comb, lcm

def column(offset, k, N):
    # Some columns start strictly beyond the first nonzero binomial.
    n = 1 + offset
    p = comb(n, k)
    out = [None, p]
    for n in range(n+1, N+offset+1):
        p = 0 if n < k else 1 if n == k else n*p//(n-k)
        out.append(p)
    assert out[-1] == comb(N+offset, k)
    return out

def statistics(a, b):
    lam = (a, b, b-1, b-2)
    N = sum(lam)-1
    den = lcm(*range(1, N+1))
    A, B, C = [], [], []
    for i, p in enumerate(lam, 1):
        off = p+i-5
        A.append(column(off, p-2, N+1))
        B.append(column(off, p-1, N))
        C.append(column(off, p, N))
    pairs = list(combinations(range(4), 2))
    triples = [tuple(j for j in range(4) if j != i) for i in range(4)]
    pf = dict.fromkeys(pairs, 0)
    prefix, E, e_num = [0]*4, [0]*4, [0]*4
    f1 = h1_num = 0
    choose = 1
    for t in range(1, N+1):
        choose = choose*(N-t+1)//t
        w = (1 if t % 2 else -1)*choose*(den//t)
        for i,j in pairs:
            pf[i,j] += B[i][t]*C[j][t] - B[j][t]*C[i][t]
        for r,(i,j,k) in enumerate(triples):
            prefix[r] += A[i][t]*pf[j,k] - A[j][t]*pf[i,k] + A[k][t]*pf[i,j]
            E[r] += prefix[r]
            e_num[r] += w*E[r]
        f2 = sum((-1)**i * A[i][t+1]*E[i] for i in range(4))
        assert f2 > 0 and (t != 1 or f2 == 1), (a,b,t,f2)
        f1 += f2
        h1_num += w*f1
    return tuple(Q(n,den) for n in (-e_num[1], e_num[2], e_num[3], h1_num))

known = (Q(14503,12252240), -Q(2,2078505), -Q(1,8314020), Q(24959,21162960))
assert (got := statistics(10,9)) == known, (got,known)
assert statistics(36,9)[:3] == (Q(947827,223313110020), Q(2,11165655501), Q(1,44662622004))

bs = list(range(9,129)) + [144,160,192,224,256]
hs = [1,2,3,4,8,16]
print("h | shapes | min H | (b,m) | counts W<0,=0,>0 | V=(b-1)W | "
      "H1=quadratic extrapolation | minimizing m (1,2,b,other)")
for h in hs:
    total = same = extrap = 0
    signs, argmins = [0]*3, [0]*4
    best, samples = None, []
    for b in bs:
        a = b+h
        U,V,W,H1 = statistics(a,b)
        vals = [H1] + [U+(b-m)*V-comb(b-m,2)*W for m in range(2,b+1)]
        v = min(vals)
        m = 1+vals.index(v)
        total += b
        if best is None or v < best[0]:
            best = (v,b,m)
        if v <= 0:
            print("NONPOSITIVE: a,b,m,H =", a,b,m,v, flush=True)
            raise SystemExit
        signs[1+(W>0)-(W<0)] += 1
        same += V == (b-1)*W
        extrap += H1 == U+(b-1)*V-comb(b-1,2)*W
        argmins[0 if m==1 else 1 if m==2 else 2 if m==b else 3] += 1
        if b in (9,32,128,256):
            K = Q(6,a*(a-1)*(a-2)*(a-3))
            samples.append((b,m,(10**9*v)//K,(W>0)-(W<0)))
    print(h,total,str(best[0]),(best[1],best[2]),signs,same,extrap,argmins,sep=" | ",flush=True)
    print("  (b, minimizing m, floor(10^9 min(H)/K), sign W):",samples,flush=True)
```
