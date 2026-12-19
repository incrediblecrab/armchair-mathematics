```python
from math import isqrt
import numpy as np

# Every qualifying p for ell >= 5 has chi(ell)=-1 and chi(q)=+1
# for all other primes q < 2*ell-1. Test how much of the nonresidue
# set the forced prefix can cover, using only these necessary signs.
def sign_bounds(ell, cap):
    assert cap < ell**2
    prime = np.ones(cap+1, dtype=bool)
    prime[:2] = False
    for q in range(2, isqrt(cap)+1):
        if prime[q]:
            prime[q*q::q] = False
    cutoff = 2*ell-1
    large = np.flatnonzero(prime[cutoff:]) + cutoff
    lo = np.ones(cap+1, dtype=np.int8)
    lo[ell::ell] = -1
    for j in range(1, cap//cutoff+1):
        end = large.searchsorted(cap//j, side="right")
        lo[j*large[:end]] = -1
    return lo, large

def test(ell, cap, lengths, known_p=None):
    basic = ell*(ell-1)+1
    assert 2*cap < basic  # positive x below and their reflections are disjoint mod p
    lo, large = sign_bounds(ell, cap)
    prefix = np.zeros(cap+1, dtype=np.int32)
    np.cumsum(lo[1:], dtype=np.int32, out=prefix[1:])
    if known_p:
        p = known_p
        chi = np.array([0 if not z else (1 if pow(z,(p-1)//2,p)==1 else -1)
                        for z in range(p)], dtype=np.int64)
        assert np.all(chi[1:cap+1] >= lo[1:])

    best = None
    for n in lengths:
        # T(x)=sum_{0<=y<n} chi(x+y). Its exact complete second moment
        # is n(p-n). Also T(1-n-x)=chi(-1)*T(x).
        # For each x>=1 with x+n-1<=cap, square its positive lower bound.
        bound = np.maximum(prefix[n:]-prefix[:-n], 0)
        energy = 0
        for start in range(0, len(bound), 65536):
            block = bound[start:start+65536].astype(np.int64)
            assert len(block)*n*n < 2**63
            energy += int(block @ block)
        if known_p:
            T = np.array([sum(int(chi[(x+y)%p]) for y in range(n))
                          for x in range(p)], dtype=np.int64)
            assert int(T@T) == n*(p-n) and 2*energy <= int(T@T)
        lower_p = n + (2*energy+n-1)//n
        record = (lower_p, n, energy)
        if best is None or record > best:
            best = record

    pmin, n, energy = best
    pmin = max(pmin, basic)
    H = ((ell+1)//4)**2
    print(dict(ell=ell, cap=cap, N=n, one_sided_energy_lower=energy,
               p_at_least=pmin, H=H, U_R_at_least=pmin//2-H), flush=True)

    if ell == 8191:
        # Reproduce the earlier triangular sum by an independent count.
        # For x=1..N, y=0..N-1, exactly M(q) sums are divisible by q.
        # Since 2N<ell^2 the bad-prime events here are disjoint.
        N = 2015625
        def M(q):
            a,b = divmod(N,q)
            return q*a*a + 2*a*b + max(0,2*b-q)
        S = N*N - 2*(M(ell)+sum(M(int(q)) for q in large if q<2*N))
        assert S == int((prefix[N:2*N]-prefix[:N]).sum(dtype=np.int64))
        assert S == 542673744423
        print("triangular sum independently reproduced:", S)

test(7, 20, range(1, 21), known_p=239)
test(8191, 8_000_000,
     [250000,500000,750000,1000000,1500000,2000000,2015625,
      2500000,3000000,3500000,4000000])
```
