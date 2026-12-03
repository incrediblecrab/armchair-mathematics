```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb, factorial
from time import monotonic

@cache
def strip(old, new):
    # Macdonald vertical Pieri: b_new/b_old on changed columns,
    # omitting every row that gained a cell. Shapes are column heights.
    f = Counter()
    for j in range(3):
        if new[j] == old[j]:
            continue
        for i in range(1, old[j] + 1):
            if any(u < i <= v for u, v in zip(old, new)):
                continue
            arm = sum(h >= i for h in old[j+1:])
            for heights, sign in ((new, 1), (old, -1)):
                leg = heights[j] - i
                f[arm, leg+1] += sign
                f[arm+1, leg] -= sign
    return tuple((a, b, m) for (a, b), m in f.items() if m)

def numerators(r):
    n = 6*r
    lam = (3*r, 2*r, r)  # column heights
    N = sum(comb(h, 2) for h in lam)
    A = 4*r  # n(lambda') = sum_i binom(lambda_i,2)
    K = 1 + N + n + comb(n, 2)
    # J=t^N Htilde[(1-t)X;q,t^-1]. Modified Macdonald conjugation
    # and the major-index bound give deg_q <= A; deg_t F < K.
    # In the Schur pairing, the character formula bounds the l1 norm
    # of <s_alpha[(1-t)X],s_beta> by 2^n f^alpha f^beta.
    # Both positive Kostka matrices have dimension-weighted column
    # sums <= n! at 1. Thus signed base digits are unambiguous.
    width = ((2**n * factorial(n)**2).bit_length() + 2 + 7)//8
    bits = 8*width
    base = 1 << bits
    ndigits = (A+1)*K
    L = bits*ndigits
    mask = (1 << L)-1

    def apply(v, factors, hl=False):
        for a,b,m in factors:
            if hl and a:
                continue
            z = bits*(a*K+b)
            if z >= L:
                continue
            assert z > 0
            if m > 0:
                for _ in range(m):
                    v = (v - (v << z)) & mask
            else:
                for _ in range(-m):
                    step = z
                    while step < L:
                        v = (v + (v << step)) & mask
                        step *= 2
        return v

    hook = Counter()
    for j,h in enumerate(lam):
        for i in range(1,h+1):
            hook[sum(x >= i for x in lam[j+1:]), h-i+1] += 1
    w = {lam: apply(1, [(a,b,m) for (a,b),m in hook.items()])}
    F = [0]*(3*r)
    # Forward substitution for w A = c_lambda e_lambda^T.
    # At the same time accumulate (w A(0,t))_mu.
    for a in range(lam[0],n+1):
        for b in range((n-a+1)//2, min(a,n-a)+1):
            c = n-a-b
            row = (a,b,c)
            v = w.get(row,0)
            if not v:
                continue
            diag = 0
            for j in range(b+1):
                mid = (a+b-j,j,0)
                st = strip((a,0,0),mid)
                u, u0 = apply(v,st), apply(v,st,True)
                for z in range(min(c,j)+1):
                    for y in range(j, min(mid[0],n-z-mid[0])+1):
                        col = (n-y-z,y,z)
                        last = strip(mid,col)
                        if col != row:
                            assert col > row
                            w[col] = (w.get(col,0)-apply(u,last)) & mask
                        else:
                            assert not st and not last
                            diag += 1
                        if z == 0 and y < len(F):
                            F[y] = (F[y]+apply(u0,last,True)) & mask
            assert diag == 1

    result = []
    for v in F:
        raw = v.to_bytes(ndigits*width, "little")
        f = {}
        carry = 0
        for p in range(ndigits):
            z = int.from_bytes(raw[p*width:(p+1)*width],"little") + carry
            carry = int(z >= base//2)
            z -= carry*base
            if z:
                f[divmod(p,K)] = z
        result.append(f)
    ctrl = [1]
    for i in range(1,n+1):
        ctrl = [x-y for x,y in zip(ctrl+[0]*i,[0]*i+ctrl)]
    assert result[0] == {(A,b):z for b,z in enumerate(ctrl) if z}
    return result

def differences(v):
    while v:
        yield v[0]
        v = [y-x for x,y in zip(v,v[1:])]

def test(r):
    start = monotonic()
    n = 6*r
    fs = numerators(r)
    print("r",r,"exact column control: q exponent",4*r,
          "(proposed exponent was",str(5*r)+")",flush=True)
    total = Counter()
    for s,f in enumerate(fs[1:],1):
        A = max(a for a,b in f)
        B = max(b for a,b in f)
        K = B+1
        H = {}
        for k in range(1,K+n):
            v = [0]*(A*k+B+n+1)
            for (a,b),z in f.items():
                v[a*k+b] += z
            for _ in range(n):
                v = list(accumulate(v))
            # n consecutive tail zeros prove exact polynomial division.
            # At any fixed offset past A*k+B, this tail is polynomial in
            # k of degree < n; n distinct checked k also cover all k.
            assert not any(v[A*k+B+1:])
            if min(v) < 0:
                d = next(i for i,h in enumerate(v) if h < 0)
                print("NEGATIVE FULL COEFFICIENT",r,s,k,d,v[d],flush=True)
                return False
            if k < K:
                total["finite_degree_entries"] += A*k+B+1
            if k >= K:
                H[k] = v
            if k == 2 and s == 3*r-1:
                nz = [i for i,h in enumerate(v) if h]
                print("sample (s,k)",(s,k),"support endpoints", (nz[0],nz[-1]),
                      "first/last three",v[nz[0]:nz[0]+3],v[nz[-1]-2:nz[-1]+1],
                      "internal zeros",nz[-1]-nz[0]+1-len(nz),flush=True)

        # Lines d=a*k+u, 0<=u<B. Each binomial summand has fixed
        # active status for k>=K, hence each line has degree < n.
        for a in range(A+1):
            for u in range(B):
                vals = [H[k][a*k+u] for k in range(K,K+n)]
                if min(differences(vals)) < 0:
                    print("INCONCLUSIVE line Newton sign",r,s,a,u,flush=True)
                    return False
                total["lines"] += 1

        # Gaps: k=K+x+y, d=a*k+B+x for x,y>=0.
        # Test every mixed Newton coefficient through total degree n-1.
        for a in range(A):
            grid = [[H[K+x+y][a*(K+x+y)+B+x] for y in range(n-x)]
                    for x in range(n)]
            while grid:
                if min(differences(grid[0])) < 0:
                    print("INCONCLUSIVE gap Newton sign",r,s,a,flush=True)
                    return False
                grid = [[v-u for u,v in zip(row,nextrow)]
                        for row,nextrow in zip(grid,grid[1:])]
            total["gaps"] += 1
        print("certified all k:",(r,s),"F terms",len(f),
              "q,t degrees",(A,B),flush=True)
    print("COMPLETED",r,dict(total),"seconds",round(monotonic()-start,2),flush=True)
    return True

started = monotonic()
for r in (2,3,4):
    if not test(r) or monotonic()-started > 100:
        break
```
