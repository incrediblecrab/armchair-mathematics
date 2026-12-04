```python
from itertools import product
from time import monotonic
from pysat.solvers import Solver

def solve_profile(q, s, p, h):
    # t[i], u[y] count blue middle neighbours, in increasing cap depth.
    # Window order: left cap, q middle, q middle, right cap.
    n = 2*q + p + h
    clauses = []
    nv = 0

    def var():
        nonlocal nv
        nv += 1
        return nv

    def thresholds(size):
        ans = []
        for _ in range(size):
            a = [True] + [var() for _ in range(q)] + [False]
            clauses.extend([[-a[j+1], a[j]] for j in range(1, q)])
            ans.append(a)
        return ans

    if p+h < s:
        return "UNSAT-red", None

    T, U = thresholds(p), thresholds(h)
    lower = max(0, q+s-p-h)
    if lower:
        clauses.extend([[a[lower]] for a in T+U])

    def ge(a, x):
        return True if x <= 0 else False if x > q else a[x]

    E = [[False]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            if j < p or i >= n-h:
                e = True
            elif i < p and j >= n-h:
                e = var()
                # t+u <= M forces blue. An unforced edge can always be red.
                M = 2*q+s-p-h-1
                for a in range(q+1):
                    lits = (ge(T[i], a+1), ge(U[n-1-j], M-a+1))
                    if not any(x is True for x in lits):
                        clauses.append([e] + [x for x in lits if x is not False])
            elif i < p:
                e = ge(T[i], j-p+1)
            elif j >= n-h:
                e = ge(U[n-1-j], n-h-i)
            else:
                e = (i < p+q) == (j < p+q)
            E[i][j] = e

    # Forbid exactly the paper's orientation. For length m, use only
    # the starting side needed by the recursion for a left-starting AP_(q+1).
    def extend(skip, edge, tail):
        if skip is True or edge is False or tail is False:
            return skip
        need = list(dict.fromkeys(x for x in (edge, tail) if x is not True))
        if not need:
            return True
        if skip is not False and skip in need:
            return skip
        if skip is False and len(need) == 1:
            return need[0]
        out = var()
        if skip is not False:
            clauses.append([-skip, out])
        clauses.append([-x for x in need] + [out])
        return out

    prev = [[True]*n for _ in range(n)]
    for m in range(2, q+2):
        left = (q+1-m) % 2 == 0
        cur = [[False]*n for _ in range(n)]
        for w in range(m, n+1):
            for i in range(n-w+1):
                j = i+w-1
                skip, tail = ((cur[i][j-1], prev[i+1][j]) if left else
                              (cur[i+1][j], prev[i][j-1]))
                cur[i][j] = extend(skip, E[i][j], tail)
        prev = cur
    for i in range(n):
        x = prev[i][-1]
        if x is True:
            return "UNSAT-fixed-blue", None
        if x is not False:
            clauses.append([-x])
    with Solver(name='g4', bootstrap_with=clauses) as sol:
        sol.conf_budget(180000)
        sat = sol.solve_limited()
        if sat is not True:
            return ("UNSAT" if sat is False else "UNKNOWN"), None
        pos = set(v for v in sol.get_model() if v > 0)
    vals = lambda rows: [sum(v in pos for v in row[1:-1]) for row in rows]
    return "SAT", (vals(T), vals(U))

def full_certificate(q, s, p, h, t, u, k=7):
    N = (k-1)*q+s
    blue = [[False]*N for _ in range(N)]
    for i in range(N):
        for j in range(i+1, N):
            if j < p or i >= N-h:
                b = True
            elif i < p and j >= N-h:
                b = t[i]+u[N-1-j] <= 2*q+s-p-h-1
            elif i < p:
                b = j-p < t[i]
            elif j >= N-h:
                b = N-h-i <= u[N-1-j]
            else:
                b = j-i < q
            blue[i][j] = b
    red_cycles = 0
    for a in range(N):
        dp = [int(i == a) for i in range(N)]
        for _ in range(k-1):
            dp = [sum(dp[i] for i in range(j) if not blue[i][j]) for j in range(N)]
        red_cycles += sum(dp[j] for j in range(a+1,N) if not blue[a][j])
    prev = [[1]*N for _ in range(N)]
    for m in range(2,q+2):
        left = (q+1-m)%2 == 0
        cur = [[0]*N for _ in range(N)]
        for w in range(m,N+1):
            for i in range(N-w+1):
                j = i+w-1
                cur[i][j] = (cur[i][j-1] + blue[i][j]*prev[i+1][j] if left else
                             cur[i+1][j] + blue[i][j]*prev[i][j-1])
        prev = cur
    return N, red_cycles, sum(row[-1] for row in prev)

start = monotonic()
for q in range(4, 13):
    s = (q+1)//2
    counts, unknown = {}, []
    profiles = sorted(product(range(q+1), repeat=2),
                      key=lambda pair: (abs(sum(pair)-q), max(pair), pair))
    for p,h in profiles:
        result, model = solve_profile(q,s,p,h)
        counts[result] = counts.get(result,0)+1
        if result == 'UNKNOWN':
            unknown.append((p,h))
        if model is not None:
            t,u = model
            cert = full_certificate(q,s,p,h,t,u)
            print('CANDIDATE', dict(q=q,s=s,k=7,p=p,h=h,
                  c=[v+p+1-q for v in t],d=[v+h+1-q for v in u],
                  N_redMC_blueAP=cert), flush=True)
            assert cert[1:] == (0,0)
            break
        if monotonic()-start > 235:
            break
    print('target',q,s,'profiles',sum(counts.values()),'of',len(profiles),
          'results',counts,'unknown',unknown,flush=True)
    if model is not None or monotonic()-start > 235:
        break
```
