```python
from math import comb, factorial, gcd, prod
from itertools import combinations, permutations
from time import monotonic

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def mul(a, b, K):
    if len(a) > len(b):
        a, b = b, a
    if len(a) == 1:
        return [a[0]*x for x in b[:K+1]]
    return [sum(a[i]*b[k-i] for i in range(max(0, k+1-len(b)), min(k+1, len(a))))
            for k in range(min(K+1, len(a)+len(b)-1))]

def sub(a, b):
    s = min(len(a), len(b))
    return [a[i]-b[i] for i in range(s)] + a[s:] + [-x for x in b[s:]]

def exactdiv(a, b, K):
    assert b[0] != 0
    q = []
    for k in range(K+1):
        v = (a[k] if k < len(a) else 0) - sum(
            b[i]*q[k-i] for i in range(1, min(k+1, len(b))))
        x, rem = divmod(v, b[0])
        assert rem == 0
        q.append(x)
    return q

def entries(J, K):
    # f_n(t)=(1-t)^n q_n(t/(1-t)), q_n(u)=prod_{d=1}^n(d+(n+1)u).
    r = len(J)
    want = {j+i for j in J for i in range(r)}
    es = [1] + [0]*K
    raw, content = {}, {}
    for n in range(max(want)+1):
        if n:
            es = [n*es[0]] + [n*es[k]+es[k-1] for k in range(1, K+1)]
        if n in want:
            a = [es[k]*(n+1)**k for k in range(min(n,K)+1)]
            content[n] = gcd(*a)
            raw[n] = [v//content[n] for v in a]
    scale = [gcd(*(content[j+i] for i in range(r))) for j in J]
    A = [[[Z(v*(content[j+i]//g)) for v in raw[j+i]] for j,g in zip(J,scale)]
         for i in range(r)]
    return A, scale

def taildet(B, K):
    def minor2(i, j, u, v):
        return sub(mul(B[i][u], B[j][v], K), mul(B[i][v], B[j][u], K))
    q = len(B)
    out = [0]
    if q == 3:
        for j in range(q):
            a,b = [x for x in range(q) if x != j]
            term = mul(B[0][j], minor2(1,2,a,b), K)
            out = sub(out, term if j%2 else [-x for x in term])
    else:
        assert q == 4
        for u,v in combinations(range(q), 2):
            a,b = [x for x in range(q) if x not in (u,v)]
            term = mul(minor2(0,1,u,v), minor2(2,3,a,b), K)
            out = sub(out, term if (1+u+v)%2 else [-x for x in term])
    return out

def coefficients(J, q, K):
    r = len(J)
    D = sum(J) + r*(r-1)//2
    A,scale = entries(J,K)
    diag = [1]
    for i in range(r):
        diag = mul(diag,A[i][i],K)
    prev = [1]
    for p in range(r-q):
        pivot = A[p][p]
        for i in range(p+1,r):
            for j in range(p+1,r):
                z = sub(mul(pivot,A[i][j],K),mul(A[i][p],A[p][j],K))
                A[i][j] = z if p == 0 else exactdiv(z,prev,K)
        prev = pivot
    s = r-q
    z = taildet([row[s:] for row in A[s:]], K)
    for _ in range(q-1):
        z = exactdiv(z,prev,K)
    def back(x):
        return [sum((-1)**(k-i)*comb(D-i,k-i)*x[i] for i in range(min(k+1,len(x))))
                for k in range(K+1)]
    c,d = back(z),back(diag)
    V = prod(b-a for a,b in combinations(J,2))
    rising = prod(prod(range(j+1,j+i+1)) for i,j in enumerate(J))
    assert c[0]*rising == d[0]*V and all(x>0 for x in d)
    return c,d,scale

def less(x,y):
    return y is None or x[0]*y[1] < y[0]*x[1]

def brief(x):
    a,b,tag = x
    # floor(10^s R) gives a reproducible 13-significant-digit enclosure.
    s = 12
    while abs(a)*10**s < b*10**12 and a:
        s += 1
    return (tag, int(a*10**s//b), s)

best = {}
local_by_r = {}
summ = {}
start = monotonic()

def record(fam,r,m,N,J,q,K,lo):
    c,d,scale = coefficients(J,q,K)
    tag = lambda k: (fam,r,m,N,k)
    st = summ.setdefault(fam,[0,0,0,0,0])
    st[0] += 1
    st[1] += K-lo+1
    st[2] += sum(c[k]>0 for k in range(lo,K+1))
    st[3] += int(all(c[k]*d[0] > c[0]*d[k] for k in range(max(1,lo),K+1)))
    st[4] += int(all(c[k]*d[k-1] > c[k-1]*d[k] for k in range(1,K+1)))
    if any(c[k] <= 0 for k in range(lo,K+1)):
        for k in range(lo,K+1):
            if c[k] <= 0:
                print("NONPOSITIVE", tag(k), "I",tuple(range(r)),"J",J,
                      "scaled signed coefficient",hex(int(c[k])),flush=True)
    for low in sorted({lo, max(1,lo), max(2,lo)}):
        loc = None
        for k in range(low,K+1):
            x = (c[k],d[k],tag(k))
            if less(x,loc):
                loc = x
        a,b,idx = loc
        g = gcd(int(a),int(b))
        loc = (a//g,b//g,idx)
        if less(loc,best.get((fam,low))):
            best[fam,low] = loc
        if low == 2:
            if less(loc,local_by_r.get((fam,r))):
                local_by_r[fam,r] = loc
            if fam == 'blocks':
                print("BLOCK_MIN",brief(loc),flush=True)
    if fam=='tails' and r==4 and m==1:
        # Independent Leibniz extraction directly from (8.1), without changing variables.
        def direct(n):
            a = [1]
            for h in range(1,n+1):
                a = mul(a,[n+1-h,h],K)
            return a
        f = {i+j:direct(i+j) for i in range(r) for j in J}
        total = [0]*(K+1)
        for perm in permutations(range(r)):
            a = [1]
            for i,j in enumerate(perm):
                a = mul(a,f[i+J[j]],K)
            sign = (-1)**sum(x>y for x,y in combinations(perm,2))
            total = [x+sign*y for x,y in zip(total,a)]
        assert total == [x*prod(scale) for x in c]
        print("DIRECT_CHECK",J,"c =",total,"diag =",[int(x*prod(scale)) for x in d],flush=True)

for m in range(5,13):
    N = 2**m
    record('blocks',8,m,N,(0,1,2,3,N,N+1,N+2,N+3),4,4*m,2)
for r in range(4,13):
    for m in range(1,9):
        N = r*2**m
        record('tails',r,m,N,(*range(r-3),N,N+1,2*N),3,m+2,0)
    print("TAIL_MIN_K_GE_2",brief(local_by_r['tails',r]),flush=True)
print("SUMMARY: minors, tested, strictly positive, minors above R0 at all tested k>0, minors increasing from k=0",summ)
for key,x in best.items():
    print("GLOBAL",key,brief(x),"reduced bit lengths",int(x[0]).bit_length(),int(x[1]).bit_length())
    if max(int(x[0]).bit_length(),int(x[1]).bit_length()) < 1600:
        print("EXACT",int(x[0]),"/",int(x[1]))
print("seconds",round(monotonic()-start,2))
```
