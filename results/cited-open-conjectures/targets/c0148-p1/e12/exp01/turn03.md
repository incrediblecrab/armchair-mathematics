```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import accumulate
from math import comb, factorial
from time import monotonic
import numpy as np

def parts(n, cap):
    if n == 0:
        yield ()
    for v in range(min(n, cap), 0, -1):
        for tail in parts(n-v, v):
            yield (v,) + tail

def op_row(eta):
    L = len(eta)
    p, b = [0]*L, [0]*L
    M, H = Counter(), defaultdict(Counter)
    def visit(i, mask, sg):
        if i < 0:
            beta = tuple(sorted(filter(None, b), reverse=True))
            if beta != eta:
                M[beta] += sg
                h = H[beta]
                for a,w in zip(b,p):
                    h[a,L-1-w] += sg
            return
        allowed = mask & ~((1 << max(0,i-eta[i]))-1)
        while allowed:
            bit = allowed & -allowed
            allowed -= bit
            w = bit.bit_length()-1
            b[i],p[i] = eta[i]+w-i,w
            visit(i-1, mask-bit, -sg if ((bit-1)&~mask).bit_count()%2 else sg)
    visit(L-1,(1<<L)-1,1)
    out = []
    for beta,h in H.items():
        assert beta > eta
        for i,v in enumerate(eta):
            h[v,L-1-i] -= M[beta]
        out.append((beta,M[beta],[(a,j,k) for (a,j),k in h.items() if k]))
    return out

class Witness(Exception):
    pass

def certify(mu,lam,b,st):
    n = sum(mu)
    A,B = min(c for j,c in b),max(c for j,c in b)
    J,K = min(j for j,c in b),max(j for j,c in b)
    G,W,D = K-J,B-A+1,B-A+2

    def profile(d):
        lo = A+J*d
        z = [0]*(G*d+W)
        for (j,c),a in b.items():
            z[j*d+c-lo] += a
        # Exact division by 1-u at each stage; the last coefficient is
        # the remainder at u=1, and all later cumulative sums equal it.
        for _ in range(n):
            z = list(accumulate(z))
            assert z[-1] == 0, ("tail",mu,lam,d)
        if min(z) < 0:
            i = next(i for i,v in enumerate(z) if v<0)
            m = lo+i
            v = sum(a*comb(m-j*d-c+n-1,n-1) for (j,c),a in b.items()
                    if j*d+c <= m)
            assert v == z[i] < 0
            raise Witness((mu,lam,d,m,v,sorted(b.items())))
        return z

    for d in range(1,D):
        profile(d)
    st["direct_small_profiles"] += D-1

    @lru_cache(None)
    def grid(x):
        d = D+x
        z = profile(d)
        return np.array(z+[0]*(d-W), dtype=object).reshape(G+1,d)

    # All array arithmetic is on arbitrary-precision Python integers.
    strips = np.stack([grid(x)[:,:W] for x in range(n)])
    for i in range(1,n):
        strips[i:] = strips[i:] - strips[i-1:-1]
    badstrips = np.argwhere(np.any(strips < 0,axis=0))
    st["strips"] += (G+1)*W
    st["gaps"] += G

    gaps = np.zeros((n,n,G),dtype=object)
    for x in range(n):
        s = np.arange(x+1)
        gaps[s,x-s,:] = grid(x)[:-1,W:W+x+1].T
    for i in range(1,n):
        gaps[i:,:n-i] = gaps[i:,:n-i] - gaps[i-1:-1,:n-i]
    for k in range(1,n):
        gaps[:n-k,k:] = gaps[:n-k,k:] - gaps[:n-k,k-1:-1]
    a,k = np.triu_indices(n)
    badgaps = np.flatnonzero(np.any(gaps[a,k-a,:] < 0,axis=0))

    def diffs(v):
        out = []
        while v:
            out.append(v[0])
            v = [y-x for x,y in zip(v,v[1:])]
        return out

    def line(f):
        for a in range(1+20):
            if min(diffs([f(a+i) for i in range(n)])) >= 0:
                return True
            # profile() checked the point cut away on the next shift.
        return False

    failures = []
    for j,c in badstrips:
        j,c = int(j),int(c)
        if not line(lambda x:grid(x)[j,c]):
            failures.append(("strip", j+J,c+A))
    for j in badgaps:
        j = int(j)
        def f(s,r):
            return grid(s+r)[j,W+s]
        for a in range(21):
            rows = [diffs([f(a+i,a+k) for k in range(n-i)]) for i in range(n)]
            if all(min(diffs([rows[i][k] for i in range(n-k)]))>=0
                   for k in range(n)):
                break
            if not line(lambda x:f(a,a+x)) or not line(lambda x:f(a+1+x,a)):
                failures.append(("gap boundary",j+J,a))
                break
        else:
            failures.append(("gap core",j+J))
    st["regions_requiring_retry"] += len(badstrips)+len(badgaps)
    grid.cache_clear()
    return failures

def run():
    start = monotonic()
    for n in (5,13,14,15,16):
        ps = list(parts(n,n))
        prefix = {p:tuple(accumulate(p+(0,)*(n-len(p)))) for p in ps}
        rows = {eta:op_row(eta) for eta in ps}
        bound = 2**n*factorial(n)**2
        bytewidth = (bound.bit_length()+8)//8
        bits = 8*bytewidth
        base = 1<<bits
        st,unresolved = Counter(),[]
        for ix,mu in enumerate(ps):
            if monotonic()-start > 247:
                print("PARTIAL n,sources_done,total_sources,counts,unresolved",
                      n,ix,len(ps),dict(st),unresolved[:5],flush=True)
                return
            Q = sum(comb(a,2) for a in mu)
            T = sum((i+1)*v for i,v in enumerate(mu))
            W = Q+1
            def powat(a,j):
                return 1 << (bits*(a+W*j))
            diag = 1
            for i,a in enumerate(mu):
                for x in range(a):
                    diag *= 1-powat(a-1-x,1+sum(w>x for w in mu[i+1:]))
            mon = {mu:diag}
            for eta in ps[ix:]:
                if any(a<b for a,b in zip(prefix[mu],prefix[eta])):
                    continue
                L = len(eta)
                if mu == eta:
                    sch = diag
                else:
                    num = corr = 0
                    for beta,m,h in rows[eta]:
                        v = mon.get(beta,0)
                        if v:
                            corr += m*v
                            num += v*sum(k*powat(a,j) for a,j,k in h)
                    pivot = sum(powat(a,L-1-i)-powat(b,L-1-i)
                                for i,(a,b) in enumerate(zip(mu+(0,)*L,eta)))
                    sch,rem = divmod(num,pivot)
                    assert rem == 0
                    mon[eta] = sch-corr
                st["dominated"] += 1
                if not sch:
                    st["generic_zero"] += 1
                    continue
                # Balanced radix decode. Q bounds the q-degree by (2.5);
                # the coefficient bound counts signings, fillings and alternant terms.
                sign = 1 if sch>0 else -1
                z = abs(sch)
                raw = z.to_bytes(((z.bit_length()+bits-1)//bits)*bytewidth,"little")
                carry,b = 0,{}
                for e,i in enumerate(range(0,len(raw),bytewidth)):
                    digit = int.from_bytes(raw[i:i+bytewidth],"little")+carry
                    carry = int(digit > base//2)
                    digit -= carry*base
                    if digit:
                        j,a = divmod(e,W)
                        assert j<=T and abs(digit)<=bound
                        b[j,n-a] = sign*digit
                if carry:
                    j,a = divmod(len(raw)//bytewidth,W)
                    b[j,n-a] = sign
                assert all(b.get((T-j,2*n-Q-c),0)==(-1)**n*v
                           for (j,c),v in b.items())
                fail = certify(mu,eta,b,st)
                if fail:
                    unresolved.append((mu,eta,fail[:3]))
                else:
                    st["all_d_pairs"] += 1
        st["triangular_zeros"] = len(ps)**2-st["dominated"]
        if n==5:
            assert (st["all_d_pairs"],st["strips"],st["gaps"],
                    st["regions_requiring_retry"]) == (28,1230,202,0)
        print("COMPLETE n,counts,unresolved_count,examples,elapsed",n,dict(st),
              len(unresolved),unresolved[:3],round(monotonic()-start,1),flush=True)

try:
    run()
except Witness as w:
    print("NEGATIVE FULL COEFFICIENT: mu,lambda,d,m,value,signed numerator",w.args[0])
```
