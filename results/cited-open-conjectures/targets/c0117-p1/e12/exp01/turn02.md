```python
from math import comb, factorial
from collections import Counter

# Recheck the insertion endpoints at the first n not covered by the log.
# Exact long-side rows are needed for the full D whenever an endpoint fails.
N, M = 262, 42
B = [[comb(t, h)**2 for h in range(t+1)] for t in range(N+1)]
P = [[0]*(M+1) for _ in range(N+1)]
P[0][0] = 1
old = [1] + [0]*N
for k in range(1, M+1):
    # V[t] = 4^t (t!)^2 a_t in Bornemann (35); C[t] counts LIS <= k.
    V = [0]*(N+1)
    V[k+1] = k+1
    C = [1] + [0]*N
    for t in range(1, N+1):
        if t > k+1:
            num = -(4*t-6)*t*t*V[t-1] + 2*sum(
                h*(3*(t-h)-2)*B[t][h]*V[h]*V[t-h]
                for h in range(k+1, t-k))
            V[t], rem = divmod(num, t*((t-1)**2-k*k))
            assert rem == 0
        C[t], rem = divmod(t*t*C[t-1] - sum(
            B[t][h]*V[h]*C[t-h] for h in range(k+1, t+1)), t)
        assert rem == 0 and C[t] >= old[t]
        P[t][k] = C[t]-old[t]
    old = C

assert all(sum(P[t]) == factorial(t) for t in range(M+1))
assert P[12][1:5] == [1,208011,24584693,153315999]
def p(t,i):
    return P[t][i] if 0 <= i <= min(t,M) else 0
def D(m,n,d):
    assert d <= M and n+1 <= N
    return sum(p(m-1,i)*p(n+1,d-i)-p(m,i)*p(n,d-i)
               for i in range(m+1))
def ceildiv(x,y):
    return -((-x)//y)

# The two widths not immediately covered by n >= s+i+1 at n=2s-1.
for s in range(3,M):
    assert p(s+1,s)-p(s,s-1) == 2*s-1
    assert p(s+1,s-1)-p(s,s-2) == 2*s*(s-1)*(s-2)

first_failure = None
signs = Counter()
certified_m = []
summary = []
for m in range(12,M+1):
    s = m-1
    cuts = {}
    failed_degrees = []
    for d in range(12,m+1):
        # Here ell <= d-1 < m <= n, so the set of feasible splits is fixed.
        cut = m
        worst = None
        for i in range(1,m+1):
            ell = d-i
            if ell < 1:
                continue
            a,b,c = p(s,i),p(s,i-1),p(m,i)
            assert a > 0
            cut = max(cut, ceildiv(c-b,a))
            if b:
                cut = max(cut, ell-1+ceildiv(c-ell*a,b))
            else:
                assert ell*a >= c
            L, R = 261*a+b-c, ell*a+(262-ell)*b-c
            w = (min(L,R),i,ell,L,R,a,b,c)
            worst = w if worst is None else min(worst,w)
        cuts[d] = cut
        assert (cut <= 261) == (worst[0] >= 0)
        if cut > 261:
            failed_degrees.append(d)
            full = D(m,261,d)
            signs[(full>0)-(full<0)] += 1
            if first_failure is None:
                first_failure = (m,261,d,cut,worst,full)
            if full < 0:
                print("NEGATIVE FULL COEFFICIENT",m,261,d,full)
    if not failed_degrees:
        certified_m.append(m)
    worst_d = max(cuts,key=cuts.get)
    summary.append((m,worst_d,cuts[worst_d],cuts[m],max(failed_degrees,default=11)+1))

print("All d=12..m pass both endpoints from n=261 for m:",certified_m)
print("(m, worst d, its exact endpoint cutoff, cutoff at d=m, first d of passing suffix at n=261):")
print(summary)
print("Full D signs for every failed (m,261,d):",dict(signs))
print("First such (m,n,d,cut,(minF,i,ell,left,right,a,b,c),full D):",first_failure)
```
