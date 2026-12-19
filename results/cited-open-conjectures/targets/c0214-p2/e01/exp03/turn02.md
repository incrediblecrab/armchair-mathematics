```python
from math import factorial, prod, floor
from itertools import combinations
from fractions import Fraction
from time import monotonic
import sympy as sp

def sweep(L, stats):
    D = sum(L)
    F = factorial(D-1)
    # Bound on every absolute coefficient of the scaled residual:
    # at most D! 2^(D-1) strict chains (refine to a linear extension);
    # each chain contributes at most F (D+1)! in absolute coefficient sum.
    bits = (F * factorial(D+1) * factorial(D) * 2**D).bit_length() + 1
    B = 1 << bits
    tshift = D * bits
    states = []
    def visit(p):
        r = len(p)
        if r == len(L):
            states.append(p)
            return
        hi = min(L[r], max(0, p[-1]-1)) if r else L[0]
        for j in range(hi+1):
            visit(p+(j,))
    visit(())
    ix = {p:i for i,p in enumerate(states)}
    cut = next(i for i,p in enumerate(states) if p[0] == L[0])
    N = len(states)
    edges = [[] for _ in L]
    for j,p in enumerate(states):
        for r,v in enumerate(p):
            if v:
                i = ix.get(p[:r]+(v-1,)+p[r+1:])
                if i is not None:
                    edges[r].append((i,j))
    downward = [e for row in reversed(edges) for e in reversed(row)]
    pre = [(i,j) for i,j in downward if j < cut]

    # W[k][i] = sum_s A_i(k,s) binom(B+k-s,k-s), for every inner
    # shape i simultaneously; u counts starts without the mark and
    # v counts unweighted chains starting with the mark already present.
    u = [0]*cut
    v = [0]*(N-1)+[1]
    W = [u]
    weight = 1
    for k in range(1,D+1):
        a,b = u.copy(),v.copy()
        for i,j in pre:
            a[i] += a[j]
        for i,j in downward:
            b[i] += b[j]
        u = [aa-uu+weight*bb for aa,uu,bb in zip(a,u,b)]
        v = [0]*cut+[bb-vv for bb,vv in zip(b[cut:],v[cut:])]
        W.append(u)
        weight = weight*(B+k)//k

    cache = {}
    for i,M0 in enumerate(states[:cut]):
        M = tuple(z for z in M0 if z)
        if not 1 <= len(M) <= 3:
            continue
        d = D-sum(M)
        if d not in cache:
            tail = [1]*(d+1)
            for k in range(d-1,0,-1):
                tail[k] = tail[k+1]*(B+k+1)
            H = (((1 << (tshift*d))-1)//(B-1)) << (bits-1)
            cache[d] = tail,H
        tail,H = cache[d]
        # Q(n,t) = F (n+d)! Omega_n(t) / (t(t+1)...(t+n)).
        # Compute Q(B,B^D) by Horner in the basis (t-1)...(t-k+1).
        assert W[1][i] == 1 and W[d][i] > 0
        q = 0
        for k in range(d,0,-1):
            q = (q << tshift)-k*q+W[k][i]*tail[k]
        packed = F*q + H
        # The half-base offset puts zero in the middle of every digit:
        # no signed coefficient can borrow or carry into another digit.
        bad = H & ~packed
        coefficient = lambda r,j: ((packed >> (tshift*r+bits*j)) & (B-1)) - B//2
        c = Fraction(coefficient(0,0), F*factorial(d))
        stats["cores"] += 1
        stats["zero_linear_at_0"] += c == 0
        if c > 0 and (stats["min"] is None or c < stats["min"][0]):
            stats["min"] = (c,L,M)
        if L == (7,6,5,3,1) and M == (5,2):
            assert c == Fraction(541,90090) and bad == 0
        if not bad:
            continue
        stats["mixed"] += 1
        if stats["mixed"] <= 3:
            print("mixed residual",L,M,flush=True)
        if bad & ((1 << tshift)-1):
            stats["mixed_linear"] += 1
            X = sp.Symbol("n")
            P = sp.Poly.from_list([coefficient(0,j) for j in reversed(range(d))],X)
            intervals = P.intervals(inf=0,eps=sp.Rational(1,4))
            ns = {0}
            for (lo,hi),m in intervals:
                for a in (floor(lo),floor(hi)):
                    ns.update(n for n in range(a-1,a+3) if n>=0)
            for n in sorted(ns):
                val = int(P.eval(n))
                if val < 0:
                    print("WITNESS", (L[0]+n,)+L[1:], M, "arm",n, "degree",1,
                          "coefficient",Fraction(val,F*prod(n+j for j in range(1,d+1))),
                          flush=True)
                    return False
        # Negative digits of Q need not be counterexamples. Test the actual
        # t coefficients, multiplying back all the removed linear factors.
        for n in (0,1,2,4,8,16,32):
            a = [sum(coefficient(r,j)*n**j for j in range(d)) for r in range(d)]
            if min(a)>=0:
                continue
            for j in range(1,n+1):
                a = [j*z+y for z,y in zip(a+[0],[0]+a)]
            for r,z in enumerate(a,1):
                if z<0:
                    print("WITNESS", (L[0]+n,)+L[1:], M, "arm",n,"degree",r,
                          "coefficient",Fraction(z,F*factorial(n+d)),flush=True)
                    return False
    return True

start = monotonic()
for m in range(5,14):
    stats = dict(cores=0,mixed=0,mixed_linear=0,zero_linear_at_0=0,min=None)
    outer = 0
    for tri in combinations(range(1,m-1),3):
        L = (m,m-1)+tri[::-1]
        if not sweep(L,stats):
            raise SystemExit
        outer += 1
        if monotonic()-start > 235:
            print("partial block",m,"last",L,"outer shapes",outer,stats,flush=True)
            raise SystemExit
    print("complete block: first part",m,"outer shapes",outer,stats,flush=True)
```
