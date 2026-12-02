```python
from math import comb, lcm
from fractions import Fraction
from time import monotonic
import numpy as np

def parts(s):
    return tuple(i+1 for i in reversed(range(s.bit_length())) if s >> i & 1)

def sweeps(n):
    edges = {}
    for s in range(1 << n):
        free = ((s << 1) | 1) & ~s & ((1 << n)-1)
        while free:
            bit = free & -free
            free ^= bit
            row = (s // (2*bit)).bit_count()
            a,b = edges.setdefault((row,row+bit.bit_length()-1),([],[]))
            a.append(s)
            b.append((s | bit) ^ (bit >> 1))
    return [(np.array(a),np.array(b)) for _,(a,b) in sorted(edges.items())]

def run(N):
    n,D = N-1,2*N-2
    S = 1 << n
    E = sweeps(n)
    v = np.arange(S)
    # Index a column by lambda with part N removed. Removing the last
    # column of the shifted diagram gives the maximal unmarked ideal below it.
    link = np.array([s | (1 << ((S-1-s).bit_length()-1)) if s<S-1 else s
                     for s in range(S)])
    B = np.zeros((S,S),dtype=np.int32)
    B[link,v] = 1
    den = lcm(*( (D+1)*comb(D,j) for j in range(D+1) ))
    # ELL is the numerator of the integral with denominator den.
    ELL = B.astype(np.int64)*(den//(D+1))
    seedvals = []
    seedrow = sum(1<<(i-1) for i in (10,6,2))
    seedcol = (S-1)^seedrow
    if N==13:
        seedvals.append(int(B[seedrow,seedcol]))
    neg = 0
    peak = 1
    chunk = 96
    # Write P(z)=(1+z)^D K(z/(1+z)). The marked deletion equation gives
    # P_j=binom(D+1,j) H0 - A^-1 P_{j-1} A. A is the (N-1)-width zeta
    # matrix and (H0)_{u,v}=[u=link[v]]. P_{D+1}=0 verifies the degree
    # bound *as an identity*, including for incomparable and empty entries.
    for j in range(1,D+2):
        for h in range(0,S,chunk):
            block = B[:,h:h+chunk]
            W = block.astype(np.int64,order='C')
            for a,b in E:
                W[a] -= W[b]
            # Each partial sweep visits any endpoint by at most one path
            # (the changed cells have a prescribed order), so intermediate
            # signed 64-bit entries are bounded by S * max(abs(block)).
            assert W.min() >= -2**31 and W.max() < 2**31
            block[:] = W
        m,M = 0,0
        for h in range(0,S,chunk):
            block = B[h:h+chunk,:]
            W = block.T.astype(np.int64,order='C')
            for a,b in E:
                W[b] += W[a]
            W *= -1
            keep = v[(link>=h) & (link<h+chunk)]
            W[keep,link[keep]-h] += comb(D+1,j)
            lo,hi = int(W.min()),int(W.max())
            assert -2**31<=lo and hi<2**31
            m,M = min(m,lo),max(M,hi)
            block[:] = W.T
            if j<=D:
                weight = den//((D+1)*comb(D,j))
                assert max(-lo,hi)*weight*(D+1)<2**63
                ELL[h:h+chunk,:] += W.T*weight
                neg += int(np.count_nonzero(W<0))
        peak = max(peak,-m,M)
        if N==13 and j<=D:
            seedvals.append(int(B[seedrow,seedcol]))
        if j==D+1:
            assert m==M==0,(N,m,M)
    if N==13:
        assert [(k,x) for k,x in enumerate(seedvals) if x]==list(zip(
            range(9,16),(2,44,590,2824,590,44,2)))
    # Classify the actual cell sets independently: active rows must be
    # consecutive, and every consecutive pair must overlap in a column.
    rows = np.zeros((S,N+1),dtype=np.int16)
    for s in range(S):
        p = parts(s)
        rows[s,:len(p)] = p
    cnt = valid = mismatches = 0
    smallest = None
    winners = 0
    first = None
    for h in range(0,S,chunk):
        pp = rows[h:h+chunk]
        la = np.zeros((len(pp),N+1),dtype=np.int16)
        la[:,0] = N
        la[:,1:] = pp[:,:N]
        ok = np.ones((S,len(pp)),dtype=bool)
        conn = ok.copy()
        lower = np.zeros_like(ok)
        for i in range(N-1,-1,-1):
            u,L = rows[:,i,None],la[:,i]
            ok &= (u<=L)
            conn &= ~lower | ((u<L) & (u<=la[:,i+1]))
            lower |= u<L
        conn &= ok
        t = ELL[:,h:h+chunk]
        mismatches += np.count_nonzero(conn!=(t>0))
        assert not np.any(t[~ok]) and t.min()>=0
        cnt += np.count_nonzero(conn)
        valid += np.count_nonzero(ok)
        if np.any(conn):
            z = int(t[conn].min())
            if smallest is None or z<smallest:
                smallest,winners = z,0
                a,b = np.argwhere(t==z)[0]
                first = ((N,)+parts(int(h+b)),parts(int(a)))
            if z==smallest:
                winners += np.count_nonzero(t==z)
    assert not neg and not mismatches,(N,neg,mismatches)
    print("width",N,"admissible marked intervals",valid,"connected",cnt,
          "negative elevated Bernstein entries",neg,"largest entry",peak,
          "min positive linear",Fraction(smallest,den),"multiplicity",winners,
          "first minimizer",first,"elapsed",round(monotonic()-start,1),flush=True)
    return cnt

start = monotonic()
count = sum(run(N) for N in range(1,14))
print("All widths through 13: connected cores",count,flush=True)
```
