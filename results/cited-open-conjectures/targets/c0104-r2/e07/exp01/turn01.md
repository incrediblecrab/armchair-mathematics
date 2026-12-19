```python
from math import comb, factorial, lcm, prod
from collections import Counter
import gzip, json, os, tempfile, time

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def vand(J):
    return prod(y - x for i, y in enumerate(J) for x in J[:i])

def det_plan(r):
    plan = []
    for mask in range(1, 1 << r):
        cols = [j for j in range(r) if mask >> j & 1]
        i = len(cols) - 1
        plan.append((i, [(mask ^ (1 << j), j, (i-k) % 2 == 0)
                         for k, j in enumerate(cols)]))
    return plan

def packed_det(J, P, plan, mask):
    dp = [Z(1)]
    for i, terms in plan:
        total = 0
        for prev, j, plus in terms:
            term = dp[prev] * P[i + J[j]]
            total = total + term if plus else total - term
        dp.append(total & mask)
    return dp[-1]

def interpolate_values(nodes, values):
    # Integer monomial coefficients, in ascending order.
    tab = values[:]
    newton = []
    for k in range(len(values)):
        newton.append(tab[0])
        tmp = []
        for i in range(len(tab)-1):
            t, rem = divmod(tab[i+1]-tab[i], nodes[i+k+1]-nodes[i])
            assert rem == 0
            tmp.append(t)
        tab = tmp
    p = [newton[-1]]
    for i in range(len(newton)-2, -1, -1):
        p = [newton[i]-nodes[i]*p[0]] + [
            p[j-1]-nodes[i]*p[j] for j in range(1,len(p))
        ] + [p[-1]]
    return p

def independent_det(J):
    # Direct integer Bareiss check at x=a=b=1.
    A = [[1 if n == 0 else (1+n)**(n-1) for n in (i+j for j in J)]
         for i in range(len(J))]
    last = 1
    for k in range(len(J)-1):
        pivot = A[k][k]
        assert pivot
        for i in range(k+1,len(J)):
            for j in range(k+1,len(J)):
                q, rem = divmod(A[i][j]*pivot-A[i][k]*A[k][j],last)
                assert not rem
                A[i][j] = q
        last = pivot
    return A[-1][-1]

def scan(r):
    start = time.monotonic()
    d = comb(r,2)
    M, G = 3*d, 4*d+1   # one extra gap for an out-of-interpolation check
    Js = {(s,g): tuple(k+g*(s+k//2) for k in range(r))
          for s in (0,1) for g in range(G+1)}
    Dmax = max(d+sum(J) for J in Js.values())
    N = max(J[-1]+r-1 for J in Js.values())
    L = M//2
    # At (a,b)=((z+1)t,-zt), a+b=t and ab=-z(z+1)t^2.
    nodes = [-z*(z+1) for z in range(L+1)]
    # Uniform absolute bound for every m<=M in the signed permutation sum.
    W = 2 + max((factorial(r)*comb(Dmax,m)*((L+1)*N)**m).bit_length()
                for m in range(M+1))
    base = 1 << W
    half = base >> 1
    mask = (Z(1) << (W*(M+1)))-1
    offset = half*sum(1 << (W*m) for m in range(M+1))
    plan = det_plan(r)
    samples = {key: [[] for _ in range(M+1)] for key in Js}
    for z in range(L+1):
        P = [Z(1)]*(N+1)
        for n in range(2,N+1):
            y = Z(1)
            for h in range(1,n):
                c = (2*z+1)*h-z*n
                y = (y + ((c*y) << W)) & mask
            P[n] = y
        for key,J in Js.items():
            value = int(packed_det(J,P,plan,mask)) + offset
            for m in range(M+1):
                coef = (value & (base-1))-half
                value >>= W
                if m < d:
                    assert coef == 0
                else:
                    samples[key][m].append(coef)
    raw = {}
    for key,J in Js.items():
        total = 0
        for m in range(d,M+1):
            k = m//2
            v = samples[key][m]
            e = interpolate_values(nodes[:k+1],v[:k+1])
            for i in range(k+1,len(v)):
                assert sum(h*nodes[i]**j for j,h in enumerate(e)) == v[i]
            row = [sum(e[j]*comb(m-2*j,u-j) for j in range(u+1))
                   for u in range(k+1)]
            for u,coef in enumerate(row):
                raw[key,m,u] = coef
                total += coef*(1 if u == m-u else 2)
            if m == d:
                assert row == [vand(J)*comb(d,u) for u in range(k+1)]
        if d+sum(J) <= M:
            assert total == independent_det(J)
    del samples
    fd, path = tempfile.mkstemp(prefix=f"paired_r{r}_",suffix=".json.gz",dir=".")
    records = []
    for s in (0,1):
        V = [vand(Js[s,g]) for g in range(G+1)]
        common = lcm(*V)
        counts = Counter()
        for m in range(d,M+1):
            for u in range(m//2+1):
                bound = 2*(m-d)
                tab = [raw[(s,g),m,u]*(common//V[g]) for g in range(G+1)]
                for g,val in enumerate(tab):
                    counts["sample+" if val>0 else "sample0" if val==0 else "sample-"] += 1
                    if val < 0:
                        print("NEGATIVE SAMPLE",r,s,g,Js[s,g],
                              (d+sum(Js[s,g])-m,u,m-u),raw[(s,g),m,u],flush=True)
                coeff = []
                for j in range(bound+1):
                    coeff.append(tab[0])
                    tab = [b-a for a,b in zip(tab,tab[1:])]
                assert tab and not any(tab), (r,s,m,u,"degree bound")
                records.append([s,m,u,coeff])
                counts["polynomials"] += 1
                counts["negative Newton entries"] += sum(x<0 for x in coeff)
                counts["zero Newton entries"] += coeff.count(0)
                counts["positive Newton entries"] += sum(x>0 for x in coeff)
                # The binomial basis is nonnegative on integer gaps. If needed,
                # translate its origin and check every passed integer explicitly.
                c = coeff[:]
                shift = 0
                while min(c) < 0 and shift <= G+1:
                    if c[0] < 0:
                        break
                    for j in range(len(c)-1):
                        c[j] += c[j+1]
                    shift += 1
                if min(c) >= 0:
                    counts["certified all integer gaps"] += 1
                    counts["largest certificate shift"] = max(counts["largest certificate shift"],shift)
        print("rank, shift flag, counts (u<=v):",r,s,dict(counts),flush=True)
        for g in (0,1,2,3):
            J = Js[s,g]
            m,u = M,M//2
            print("top layer",r,s,g,"J",J,"x exponent",d+sum(J)-m,
                  "a,b exponents",(u,m-u),"coefficient",raw[(s,g),m,u],flush=True)
    # Each record encodes a positive constant times the Vandermonde-normalized
    # polynomial, as sum_j coeff[j] * binomial(g,j), for exact root isolation.
    with os.fdopen(fd,"wb") as file:
        with gzip.open(file,"wt",encoding="ascii") as out:
            json.dump(records,out,separators=(",",":"))
    print("root-isolation data",path,"seconds",round(time.monotonic()-start,2),flush=True)

for rank in (5,6):
    scan(rank)
```
