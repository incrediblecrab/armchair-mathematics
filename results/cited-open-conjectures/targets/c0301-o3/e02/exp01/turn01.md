```python
from itertools import product

def admissible_series(k, N):
    # Pack coefficients into integer digits. Every suffix, for a fixed state,
    # injects into unrestricted coloured partitions with the same weight.
    bound = [1] + [0] * N
    for d in range(1, N + 1):
        for _ in range(2 if d % 2 else 3):
            for w in range(d, N + 1):
                bound[w] += bound[w - d]
    bits = max(bound).bit_length()
    digit = (1 << bits) - 1
    mask = (1 << (bits * (N + 1))) - 1

    # State before testing b_t: (a_t,b_t,c_t,L_{t-1},R_{t-1}).
    # If b+l+r > k even a zero continuation fails.
    states = [(a,b,c,l,r)
              for l in range(k + 1) for r in range(k - l + 1)
              for b in range(k - l - r + 1)
              for a in range(l + 1) for c in range(r + 1)]
    index = {s:i for i,s in enumerate(states)}
    edges = [[] for _ in states]
    for i,(a,b,c,l,r) in enumerate(states):
        for j,(x,y,z,L,R) in enumerate(states):
            u, v = L - max(a,x), R - max(c,z)
            if min(u,v) >= 0 and b + max(l,L) + max(r,R) <= k:
                edges[i].append((j, u+v, x+y+z))

    # Work backwards so all boundary profiles share one suffix computation.
    # The last two pairs have sizes > N and are forced to be zero.
    tail = [0] * len(states)
    tail[index[(0,0,0,0,0)]] = 1
    for t in range(N // 2 + 1, -1, -1):
        odd = 2*t + 1
        new = []
        for outgoing in edges:
            p = 0
            for j,h,s in outgoing:
                w = odd*h + (odd+1)*s
                if w <= N:
                    p += tail[j] << (bits*w)
            new.append(p & mask)
        tail = new

    def read(profile):
        k0,k1,k2,k3 = profile
        p = tail[index[(k0,0,k3,k0+k1,k2+k3)]]
        return [(p >> (bits*w)) & digit for w in range(N+1)]
    return read

def product_series(profile, N):
    M = 2*sum(profile) + 6
    lam = [sum(profile[i:]) for i in (1,2,3)]
    exps = [0] + [2 + int(d % 2 == 0) - 3*int(d % M == 0)
                   for d in range(1,N+1)]
    for i in range(3):
        for j in range(i+1,3):
            # i,j here are zero-based.
            for h in (lam[i]-lam[j]+j-i, lam[i]+lam[j]+5-i-j):
                assert 0 < h < M
                for start in (h, M-h):  # count both even if h = M/2
                    for d in range(start,N+1,M):
                        exps[d] -= 1
    f = [1] + [0]*N
    for d,e in enumerate(exps[1:], 1):
        if e > 0:
            for _ in range(e):
                for w in range(d,N+1):
                    f[w] += f[w-d]
        elif e < 0:
            for _ in range(-e):
                for w in range(N,d-1,-1):
                    f[w] -= f[w-d]
    return f

def recover_euler(f):
    assert f[0] == 1
    N = len(f)-1
    logder, e = [0]*(N+1), [0]*(N+1)
    for m in range(1,N+1):
        logder[m] = m*f[m] - sum(logder[i]*f[m-i] for i in range(1,m))
        z = logder[m] - sum(d*e[d] for d in range(1,m) if m % d == 0)
        e[m], rem = divmod(z,m)
        assert rem == 0
    return e

examples = {(0,0,1,0), (0,0,1,1), (0,1,1,1), (1,1,0,2),
            (1,1,2,1), (1,1,1,2)}
for k in range(1,6):
    M = 2*k + 6
    N = 4*M
    read = admissible_series(k,N)
    tested = coefficients = periods = bad_coeff = bad_period = 0
    first_c = first_p = None
    for profile in product(range(k+1), repeat=4):
        if sum(profile) != k or profile > profile[::-1]:
            continue
        f = read(profile)
        g = product_series(profile,N)
        assert g == product_series(profile[::-1],N)
        e = recover_euler(f)
        tested += 1
        for w in range(N+1):
            coefficients += 1
            if f[w] != g[w]:
                bad_coeff += 1
                item = (w,profile,f[w],g[w])
                if first_c is None or item < first_c:
                    first_c = item
        for r in range(1,N-M+1):
            periods += 1
            if e[r] != e[r+M]:
                bad_period += 1
                item = (r+M,profile,r,e[r],e[r+M])
                if first_p is None or item < first_p:
                    first_p = item
        if profile in examples:
            print("checkpoint",profile,"e[1:M+1]",e[1:M+1],
                  "counts at M,2M,3M,4M",f[M::M])
    print("k,M,N,profiles,coeff_checks,period_checks,coeff_fail,period_fail:",
          k,M,N,tested,coefficients,periods,bad_coeff,bad_period,
          "first discrepancies:",first_c,first_p,flush=True)
```
