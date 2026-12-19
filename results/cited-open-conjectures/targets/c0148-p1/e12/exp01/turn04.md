```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import accumulate
from math import comb, factorial
from time import monotonic
import numpy as np

def parts(n, cap):
    if not n:
        yield ()
    for v in range(min(n, cap), 0, -1):
        for p in parts(n-v, v):
            yield (v,) + p

def op_row(eta):
    L = len(eta)
    p, b = [0]*L, [0]*L
    M, H = Counter(), defaultdict(Counter)
    def visit(i, mask, sg):
        if i < 0:
            beta = tuple(sorted(filter(None,b), reverse=True))
            if beta != eta:
                M[beta] += sg
                h = H[beta]
                for a,w in zip(b,p):
                    h[a,L-1-w] += sg
            return
        avail = mask & ~((1 << max(0,i-eta[i]))-1)
        while avail:
            bit = avail & -avail
            avail -= bit
            w = bit.bit_length()-1
            b[i],p[i] = eta[i]+w-i,w
            visit(i-1, mask-bit, -sg if ((bit-1)&~mask).bit_count()%2 else sg)
    visit(L-1,(1<<L)-1,1)
    out = []
    for beta,h in H.items():
        for i,v in enumerate(eta):
            h[v,L-1-i] -= M[beta]
        out.append((beta,M[beta],[(a,j,k) for (a,j),k in h.items() if k]))
    return out

class Negative(Exception):
    pass

def certify(mu,lam,b,st):
    n = sum(mu)
    A,B = min(c for j,c in b),max(c for j,c in b)
    J,K = min(j for j,c in b),max(j for j,c in b)
    W,G,D = B-A+1,K-J,B-A+2
    rows = [[] for _ in range(G+1)]
    for (j,c),a in b.items():
        rows[j-J].append((c-A,a))

    def profile(d,half):
        span = G*d+W-1
        # The reciprocal numerator of degree span, after shifting to
        # exponent 0, gives a reciprocal quotient of formal degree span-n.
        end = max(0,(span-n)//2) if half else span
        z = [0]*(end+1)
        for j,row in enumerate(rows):
            off = j*d
            if off > end:
                break
            if off+W-1 <= end:
                for c,a in row:
                    z[off+c] += a
            else:
                for c,a in row:
                    if off+c <= end:
                        z[off+c] += a
        for _ in range(n):
            z = list(accumulate(z))
            if not half:
                assert z[-1] == 0, ("tail",mu,lam,d)
        if min(z) < 0:
            i = next(i for i,v in enumerate(z) if v<0)
            m = A+J*d+i
            v = sum(a*comb(m-j*d-c+n-1,n-1) for (j,c),a in b.items() if j*d+c<=m)
            assert v == z[i] < 0
            raise Negative((mu,lam,d,m,v,sorted(b.items())))
        return z

    @lru_cache(None)
    def grid(x):
        d = D+x
        z = profile(d,False)
        return np.array(z+[0]*(d-W),dtype=object).reshape(G+1,d)

    # These n specializations prove vanishing of every right tail:
    # the l-th derivative at u=1 of the numerator has d-degree <=l<n.
    strips = np.stack([grid(x)[:,:W] for x in range(n)])
    for d in range(1,D):
        profile(d,True)
    st["direct_small_profiles"] += D-1
    for i in range(1,n):
        strips[i:] -= strips[i-1:-1].copy()
    bad_s = np.argwhere(np.any(strips<0,axis=0))
    gaps = np.zeros((n,n,G),dtype=object)
    for x in range(n):
        k = np.arange(x+1)
        gaps[k,x-k,:] = grid(x)[:-1,W:W+x+1].T
    for i in range(1,n):
        gaps[i:,:n-i] -= gaps[i-1:-1,:n-i].copy()
    for k in range(1,n):
        gaps[:n-k,k:] -= gaps[:n-k,k-1:-1].copy()
    a,k = np.triu_indices(n)
    bad_g = np.flatnonzero(np.any(gaps[a,k-a,:]<0,axis=0))
    st["strips"] += (G+1)*W
    st["gaps"] += G
    st["root_retries"] += len(bad_s)+len(bad_g)

    def diffs(v):
        out = []
        while v:
            out.append(v[0])
            v = [y-x for x,y in zip(v,v[1:])]
        return out
    def line(f):
        for a in range(17):
            if min(diffs([f(a+i) for i in range(n)])) >= 0:
                return True
        return False

    failures = []
    for j,c in bad_s:
        if not line(lambda x:grid(x)[j,c]):
            failures.append(("strip",J+int(j),A+int(c)))
    for j in bad_g:
        def f(s,r):
            return grid(s+r)[j,W+s]
        for a in range(17):
            r = [diffs([f(a+i,a+k) for k in range(n-i)]) for i in range(n)]
            if all(min(diffs([r[i][k] for i in range(n-k)])) >= 0 for k in range(n)):
                break
            if not line(lambda x:f(a,a+x)) or not line(lambda x:f(a+1+x,a)):
                failures.append(("gap boundary",J+int(j),a))
                break
        else:
            failures.append(("gap core",J+int(j)))
    grid.cache_clear()
    return failures

def run():
    start = monotonic()
    for n,first in [(5,0),(14,19),(15,0)]:
        ps = list(parts(n,n))
        pref = {p:tuple(accumulate(p+(0,)*(n-len(p)))) for p in ps}
        dom = lambda p,r: all(x>=y for x,y in zip(pref[p],pref[r]))
        expected_prior = sum(dom(p,r) for p in ps[:first] for r in ps)
        if n==14:
            assert expected_prior == 2191
        op = {p:op_row(p) for p in ps}
        bound = 2**n*factorial(n)**2
        bytewidth = (bound.bit_length()+8)//8
        bits = 8*bytewidth
        base = 1<<bits
        st,unres = Counter(),[]
        print("BEGIN",n,"source index",first,"prior dominated",expected_prior,flush=True)
        for ix in range(first,len(ps)):
            if monotonic()-start > 255:
                print("PARTIAL n,start,next_index,end,counts,unresolved",
                      n,first,ix,len(ps),dict(st),unres[:3],flush=True)
                return
            mu = ps[ix]
            Q = sum(comb(a,2) for a in mu)
            T = sum((i+1)*a for i,a in enumerate(mu))
            W = Q+1
            def powat(a,j):
                return 1 << (bits*(a+W*j))
            diag = 1
            for i,a in enumerate(mu):
                for x in range(a):
                    diag *= 1-powat(a-1-x,1+sum(w>x for w in mu[i+1:]))
            mon = {mu:diag}
            for eta in ps[ix:]:
                if not dom(mu,eta):
                    continue
                L = len(eta)
                sch = diag
                if mu != eta:
                    num = corr = 0
                    for beta,m,h in op[eta]:
                        v = mon.get(beta,0)
                        if v:
                            corr += m*v
                            num += v*sum(k*powat(a,j) for a,j,k in h)
                    pivot = sum(powat(a,L-1-i)-powat(b,L-1-i)
                                for i,(a,b) in enumerate(zip(mu+(0,)*L,eta)))
                    sch,rem = divmod(num,pivot)
                    assert rem==0
                    mon[eta] = sch-corr
                st["dominated"] += 1
                if not sch:
                    st["generic_zero"] += 1
                    continue
                z = abs(sch)
                sign = 1 if sch>0 else -1
                raw = z.to_bytes(((z.bit_length()+bits-1)//bits)*bytewidth,"little")
                carry,b = 0,{}
                for e,i in enumerate(range(0,len(raw),bytewidth)):
                    digit = int.from_bytes(raw[i:i+bytewidth],"little")+carry
                    carry = int(digit>base//2)
                    digit -= carry*base
                    if digit:
                        j,a = divmod(e,W)
                        assert j<=T and abs(digit)<=bound
                        b[j,n-a] = sign*digit
                if carry:
                    j,a = divmod(len(raw)//bytewidth,W)
                    b[j,n-a] = sign
                assert all(b.get((T-j,2*n-Q-c),0)==(-1)**n*v for (j,c),v in b.items())
                fail = certify(mu,eta,b,st)
                if fail:
                    unres.append((mu,eta,fail[:3]))
                else:
                    st["all_d_pairs"] += 1
        dominated = expected_prior+st["dominated"]
        assert dominated == sum(dom(p,r) for p in ps for r in ps)
        if n==5:
            assert (st["all_d_pairs"],st["strips"],st["gaps"],st["root_retries"])==(28,1230,202,0)
        print("FINISHED n,start,end,new_counts,triangular_zeros,unresolved_count,examples,elapsed",
              n,first,len(ps),dict(st),len(ps)**2-dominated,len(unres),unres[:3],
              round(monotonic()-start,1),flush=True)

try:
    run()
except Negative as w:
    print("NEGATIVE FULL COEFFICIENT: mu,lambda,d,m,value,signed numerator",w.args[0])
```
