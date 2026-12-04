```python
from itertools import product
from time import monotonic
from pysat.solvers import Solver

def profile(q, s, p, h):
    if p+h < s:
        return False, None
    n = p+h+2*q
    clauses = []
    top = 0

    def new():
        nonlocal top
        top += 1
        return top

    def rows(m):
        out = []
        for _ in range(m):
            a = [True] + [new() for _ in range(q)] + [False]
            clauses.extend([[-a[j+1], a[j]] for j in range(1, q)])
            clauses.append([-a[q]])  # A cap vertex plus its q middle neighbours.
            low = max(0, q+s-p-h)
            if low:
                clauses.append([a[low]])
            out.append(a)
        return out

    T, U = rows(p), rows(h)
    def ge(a, x):
        return True if x <= 0 else False if x > q else a[x]

    E = [[False]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            if j < p or i >= n-h:
                e = True
            elif i < p and j >= n-h:
                e = new()
                M = 2*q+s-p-h-1
                for a in range(q+1):
                    lits = ge(T[i], a+1), ge(U[n-1-j], M-a+1)
                    if all(x is not True for x in lits):
                        clauses.append([e]+[x for x in lits if x is not False])
            elif i < p:
                e = ge(T[i], j-p+1)
            elif j >= n-h:
                e = ge(U[n-1-j], n-h-i)
            else:
                e = (i < p+q) == (j < p+q)
            E[i][j] = e

    def state(skip, e, tail):
        if skip is True or e is False or tail is False:
            return skip
        need = list(dict.fromkeys(x for x in (e, tail) if x is not True))
        if not need:
            return True
        if skip is not False and skip in need:
            return skip
        if skip is False and len(need) == 1:
            return need[0]
        v = new()
        if skip is not False:
            clauses.append([-skip,v])
        clauses.append([-x for x in need]+[v])
        return v

    prev = [[True]*n for _ in range(n)]
    for m in range(2,q+2):
        left = (q+1-m)%2 == 0
        cur = [[False]*n for _ in range(n)]
        for w in range(m,n+1):
            for i in range(n-w+1):
                j = i+w-1
                skip,tail = ((cur[i][j-1],prev[i+1][j]) if left else
                             (cur[i+1][j],prev[i][j-1]))
                cur[i][j] = state(skip,E[i][j],tail)
        prev = cur
    for row in prev:
        x = row[-1]
        if x is True:
            return False,None
        if x is not False:
            clauses.append([-x])
    with Solver(name='g4', bootstrap_with=clauses) as sol:
        sol.conf_budget(60000)
        res = sol.solve_limited()
        if res is not True:
            return res,None
        pos = set(v for v in sol.get_model() if v>0)
    return True,tuple(tuple(sum(v in pos for v in a[1:-1]) for a in rows)
                      for rows in (T,U))

def certificate(q,s,p,h,t,u,k):
    n = (k-1)*q+s
    def blue(i,j):
        if j<p or i>=n-h:
            return True
        if i<p and j>=n-h:
            return t[i]+u[n-1-j] <= 2*q+s-p-h-1
        if i<p:
            return j-p<t[i]
        if j>=n-h:
            return n-h-i<=u[n-1-j]
        return j-i<q
    B = [[i<j and blue(i,j) for j in range(n)] for i in range(n)]
    pred = [[i for i in range(j) if not B[i][j]] for j in range(n)]
    cycles = 0
    for a in range(n-k+1):
        ways = [int(i==a) for i in range(n)]
        for _ in range(k-1):
            ways = [sum(ways[i] for i in col) for col in pred]
        cycles += sum(ways[j] for j in range(a+k-1,n) if not B[a][j])
    prev = [[1]*n for _ in range(n)]
    for m in range(2,q+2):
        left = (q+1-m)%2 == 0
        cur = [[0]*n for _ in range(n)]
        for w in range(m,n+1):
            for i in range(n-w+1):
                j = i+w-1
                cur[i][j] = (cur[i][j-1]+B[i][j]*prev[i+1][j] if left
                             else cur[i+1][j]+B[i][j]*prev[i][j-1])
        prev = cur
    return n,cycles,sum(row[-1] for row in prev)

start = monotonic()
for q in range(4,17):
    # Find the best attainable offset, not just failure at the target.
    # Previous exhaustive target searches cover q <= 12.
    first = (q+1)//2 - int(q<=12)
    profiles = sorted(product(range(q+1), repeat=2),
                      key=lambda z:(sum(z),abs(z[0]-z[1]),z))
    for s in range(first,-1,-1):
        unknown = []
        found = False
        for num,(p,h) in enumerate(profiles,1):
            if monotonic()-start > 235:
                print("TIME LIMIT",q,s,"completed profiles",num-1,
                      "unknown",unknown,flush=True)
                raise SystemExit
            res,model = profile(q,s,p,h)
            if res is None:
                unknown.append((p,h))
            if res is True:
                t,u = model
                c = tuple(x+p+1-q for x in t)
                d = tuple(x+h+1-q for x in u)
                certs = [certificate(q,s,p,h,t,u,k) for k in (7,9)]
                assert all(z[1:]==(0,0) for z in certs)
                print("FEASIBLE",dict(q=q,s=s,p=p,h=h,c=c,d=d,
                      k7_k9_N_redMC_blueAP=certs,profiles_tried=num,
                      earlier_unknown=unknown),flush=True)
                found = True
                break
        if found:
            break
        print("NO MODEL",dict(q=q,s=s,profiles=len(profiles),unknown=unknown),
              flush=True)
```
