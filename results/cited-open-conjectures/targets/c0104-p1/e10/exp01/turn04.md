```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod

# Test an all-rank sign certificate for four marks: every mark below
# the largest occurs just once. The largest may have any multiplicity.
# Use the rising-factorial basis f_p(u)=(u)_p/p! at each mark threshold.
@cache
def f(p, u):
    if p < 0:
        return 0
    if u <= 0:
        return (-1)**p * comb(-u, p)
    return comb(u+p-1, p)

def det(rows):
    a = [list(row) for row in rows]
    n = len(a)
    if not n:
        return 1
    sign = prev = 1
    for i in range(n-1):
        z = next((k for k in range(i,n) if a[k][i]), None)
        if z is None:
            return 0
        if z != i:
            a[i],a[z] = a[z],a[i]
            sign = -sign
        v = a[i][i]
        for k in range(i+1,n):
            u = a[k][i]
            for l in range(i+1,n):
                a[k][l] = (v*a[k][l]-u*a[i][l])//prev
        prev = v
    return sign*a[-1][-1]

@cache
def freeze(P, vals):
    # All frozen j are <= h and cannot be changed by larger marks.
    # Row signs in f_p(j-h)=(-1)^p binom(h-j,p), the reversed frozen
    # columns, and the Laplace sign must all be included.
    k = len(vals)
    ans = []
    for A in combinations(range(len(P)), k):
        sign = (-1)**(sum(A)+comb(k,2))
        v = sign*det([[f(P[a],u) for u in vals] for a in A])
        # For a general sparse P, sum(A) need NOT equal sum(P[a]) mod 2.
        if v:
            ans.append((tuple(p for i,p in enumerate(P) if i not in A),v))
    return ans

@cache
def translate(P, step):
    if not P:
        return [((),1)]
    ans = []
    for Q in combinations(range(P[-1]+1),len(P)):
        if any(q>p for q,p in zip(Q,P)):
            continue
        v = det([[f(p-q,step) for q in Q] for p in P])
        assert v >= 0
        if v:
            ans.append((Q,v))
    return ans

def basis_certificate(J,H):
    r = len(J)
    levels = sorted(set(H))
    assert len(H)==4 and all(H.count(h)==1 for h in levels[:-1])
    state = {tuple(range(r)):prod(factorial(i) for i in range(r))}
    columns = J
    diagnostics = Counter()
    for l,h in enumerate(levels):
        if l:
            nxt = defaultdict(int)
            for P,c in state.items():
                for Q,d in translate(P,h-levels[l-1]):
                    nxt[Q] += c*d
            state = nxt
        k = sum(j<=h for j in columns)
        if k:
            vals = tuple(j-h for j in columns[:k])
            nxt = defaultdict(int)
            for P,c in state.items():
                for Q,d in freeze(P,vals):
                    if d < 0:
                        diagnostics["negative individual Laplace terms"] += 1
                    nxt[Q] += c*d
            state = {Q:c for Q,c in nxt.items() if c}
            columns = columns[k:]
            diagnostics["negative aggregated coordinates"] += sum(c<0 for c in state.values())
        if l+1 < len(levels):
            # Sum_i (n_i-h)(E_i-1) acts on this alternant by sum(P);
            # the additional potential sum_i(j_i-h) is constant.
            potential = sum(j-h for j in columns)
            state = {P:c*(sum(P)+potential) for P,c in state.items()}
        else:
            m = H.count(h)
            total = 0
            for P,c in state.items():
                for A in combinations(range(len(P)),m):
                    Q = tuple(p+(i in A) for i,p in enumerate(P))
                    if len(set(Q)) < len(Q):
                        continue
                    v = det([[f(q,j-h) for j in columns] for q in Q])
                    assert v >= 0
                    total += c*prod(P[i]+1 for i in A)*v
            return total, diagnostics

def direct(J,H):
    r = len(J)
    dp = {(0,)*r:1}
    for h in sorted(set(H),reverse=True):
        m = H.count(h)
        nxt = defaultdict(int)
        for A in combinations([i for i,j in enumerate(J) if j>h],m):
            for k,c in dp.items():
                for bits in range(1<<m):
                    n = list(k)
                    w = c
                    for a,i in enumerate(A):
                        if bits>>a&1:
                            n[i] += 1
                            w *= J[i]-h+k[i]
                        else:
                            w *= -k[i]
                    if w:
                        nxt[tuple(n)] += w
        dp = nxt
    return sum(c*prod(J[l]+k[l]-J[i]-k[i] for l in range(r) for i in range(l))
               for k,c in dp.items())

counts = Counter()
first = {}
for r in range(2,9):
    cases = {tuple(range(2,r+2)), tuple(2*i+1 for i in range(r)),
             tuple(i+(0 if i<r-3 else i-r+5) for i in range(r))}
    for J in sorted(cases):
        pool = sorted({h for h in (1,2,3,4,J[r//2]-1,J[-1]-2,J[-1]-1)
                       if 1<=h<J[-1]})
        for H in combinations_with_replacement(pool,4):
            if any(H.count(h)>1 for h in H if h!=H[-1]):
                continue
            if H.count(H[-1]) > sum(j>H[-1] for j in J):
                continue
            w,stat = basis_certificate(J,H)
            assert w == direct(J,H), (J,H,w,direct(J,H))
            counts["verified"] += 1
            counts["negative actual groups"] += w<0
            for key,n in stat.items():
                counts[key] += n
                if n and key not in first:
                    first[key] = (J,H,w,n)
            if (J,H)==((2,3,4,5),(1,2,3,4)):
                print("boundary example",J,H,w,dict(stat),flush=True)
    print("through rank",r,dict(counts),"first sign obstructions",first,flush=True)
```
