```python
from math import comb, factorial
from sympy import primerange

def interval(n, counts, pg):
    diff = [0]*(n+2)
    for j in range(1, n+1):
        w = (-1)**(j+1)*counts[j]
        for k, c in enumerate(pg[n-j]):
            z = w*c
            diff[k] += z
            diff[k+j+1] -= z
    h, acc = [], 0
    for z in diff[:n+1]:
        acc += z
        h.append(acc)
    h[n] += (-1)**n
    assert h[n] == 0 and h[:n] == h[:n][::-1]
    return h[:n]

def gamma(h):
    n, g = len(h)-1, []
    for i in range(n//2+1):
        g.append(h[i]-sum(c*comb(n-2*j,i-j) for j,c in enumerate(g)))
    return g

def sign(x):
    return int(x > 0) - int(x < 0)

def shrink(b):
    # Constant sign throughout the open cell by Bernstein positivity.
    if min(b) >= 0:
        return [1]
    if max(b) <= 0:
        return [-1]
    return b

def halve(b):
    m = len(b)-1
    if not m:
        return b, b[0], b
    left, right = [], []
    for k in range(m,-1,-1):
        left.append(b[0] << k)
        right.append(b[-1] << k)
        b = [v+w for v,w in zip(b,b[1:])]
    return shrink(left), sign(left[-1]), shrink(right[::-1])

def separators(A, C, p):
    # At common strict alternating signs, every convex combination
    # changes sign too. The endpoints y=0,1 represent z=0,-infinity.
    m = len(A)-1
    assert len(C)==m+1 and min(A+C)>0
    B = [(-p)**j*(factorial(m)//comb(m,j)) for j in range(m+1)]
    a, c = ([z*w for z,w in zip(g,B)] for g in (A,C))
    L = 1 << 64
    signs = {0:1, L:(-1)**m}
    work = [(0,L,a,c)]
    for depth in range(1,65):
        new = []
        for lo,hi,a,c in work:
            mid = (lo+hi)//2
            al,asign,ar = halve(a)
            cl,csign,cr = halve(c)
            if asign and asign == csign:
                signs[mid] = asign
            if len(al)>1 or len(cl)>1:
                new.append((lo,mid,al,cl))
            if len(ar)>1 or len(cr)>1:
                new.append((mid,hi,ar,cr))
        vals = [s for _,s in sorted(signs.items())]
        if sum(x!=y for x,y in zip(vals,vals[1:])) == m:
            return depth
        if not new:
            break
        work = new
    return None

primes = list(map(int,primerange(2,101))) + [251,997,65537,2147483647]
failures, passed, integer_cases, maxdepth = [], 0, 0, 0
for p in primes:
    N = 60 if p in (2,3,7,31,997) else 36
    powers = [p**j for j in range(N+1)]
    G, pg = [[1]], [[1]]
    for n in range(1,N+1):
        a = G[-1]+[0]
        G.append([a[j-1]+powers[j]*a[j] for j in range(n+1)])
        pg.append(interval(n,G[n],pg))
    for r in range(13,N+1):
        b, k = G[r-1]+[0], G[r-2]+[0,0]
        A = gamma(interval(r,[x-z for x,z in zip(G[r],k)],pg))
        C = gamma(interval(r,[x-(p-1)*y+(p-2)*z for x,y,z in zip(G[r],b,k)],pg))
        d = separators(A,C,p)
        if d is None:
            failures.append((r,p))
        else:
            passed += 1
            integer_cases += p
            maxdepth = max(maxdepth,d)
    if p in (2,31,97,997,2147483647):
        print("through prime",p,"certified intervals",passed,"failures",failures[:8],flush=True)
print("certified (rank,prime) intervals:",passed,"integer triples:",integer_cases,
      "largest dyadic depth needed:",maxdepth,"unresolved:",failures,flush=True)
```
