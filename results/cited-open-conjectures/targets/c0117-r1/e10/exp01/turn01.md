```python
from math import comb, factorial

S, width = 384, 9
M = S + width
C = [[comb(n, i) for i in range(n + 1)] for n in range(M + 1)]
U = [[1] + [0] * M, [1] * (M + 1)]

# For F_k(t) = sum U[k][n] t^n/(n!)^2, contiguous Gessel minors give
# F_{k-1} F_{k+1} = F_k (t F_k')' - t (F_k')^2.
for k in range(1, width):
    prev, cur = U[-2:]
    nxt = []
    for n in range(len(cur) - 1):
        c = C[n]
        a = sum(c[i]**2 * cur[i] * cur[n-i+1] for i in range(n+1))
        b = sum(c[i]*c[i+1] * cur[i+1] * cur[n-i] for i in range(n))
        z = sum(c[i]**2 * prev[i] * nxt[n-i] for i in range(1,n+1)) if k > 1 else 0
        nxt.append(a-b-z)
    U.append(nxt)

def u(n, j):
    return U[j][n] if j > 0 else 0

def p(n, k):
    return u(n, k) - u(n, k-1)

assert all(u(n, 2) == comb(2*n, n)//(n+1) for n in range(1,S+2))
# Independent Young-lattice counts of standard tableaux; RSK squares them.
shapes = {(): 1}
for n in range(1, 19):
    nxt = {}
    for shape, count in shapes.items():
        for i in range(len(shape)+1):
            if i == len(shape):
                t = shape + (1,)
            elif i == 0 or shape[i-1] > shape[i]:
                t = shape[:i] + (shape[i]+1,) + shape[i+1:]
            else:
                continue
            nxt[t] = nxt.get(t, 0) + count
    shapes = nxt
    row = [0]*(n+1)
    for t, f in shapes.items():
        row[t[0]] += f*f
    assert sum(row) == factorial(n)
    assert all(p(n,k) == (row[k] if k <= n else 0) for k in range(1,width+1))

print("d m | first growth anchor | first joint N | floor(1000*A/B), floor(1000*u_r(N+1)/(q*u_r(N))) | gap count")
for d in (8,9,10):
    r, q = d-1, (d-2)**2
    for m in range(13,2*d-1):
        a = [0]+[p(m-1,k) for k in range(1,r+1)]
        b = [0]+[p(m,k) for k in range(1,r+1)]
        def sides(n):
            return ((r-1)*u(n,r),
                    (r-1)*u(n,r-1)+sum(b[k]*u(n,d-k) for k in range(2,r+1)))
        def D(n):
            return sum(a[k]*p(n+1,d-k)-b[k]*p(n,d-k) for k in range(1,r+1))
        G = next((n for n in range(m,S+1) if u(n+1,r) >= q*u(n,r)), None)
        N = next((n for n in range(G,S+1) if sides(n)[0] > sides(n)[1]), None) if G is not None else None
        if N is None:
            print(d,m,"NO JOINT ANCHOR THROUGH",S,"growth anchor",G)
            continue
        A,B = sides(N)
        print(d,m,"|",G,"|",N,"|",1000*A//B,1000*u(N+1,r)//(q*u(N,r)),"|",max(0,N-257))
        for n in range(m,max(257,N)+1):
            x = D(n)
            A0,B0 = sides(n)
            assert x >= A0-B0, (m,n,d,x,A0-B0)
            if x <= 0:
                print("NONPOSITIVE EXACT D",m,n,d,x)
        if N > 257:
            print("minimum exact gap D and its n:",min((D(n),n) for n in range(257,N)))
print("done")
```
