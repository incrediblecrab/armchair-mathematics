```python
from math import gcd, isqrt

def cells(a, b, r, s, switch):
    sizes = [a]*4 + [b-r-s, r, s, b]
    edges = {(0,1), (2,3), (4,5), (4,6), (5,6)}
    for j, mask in enumerate(((0,1), (0,2), (0,3), (2,3)), 4):
        edges.update((i,j) for i in range(4) if ((i in mask) != switch))
    keep = [i for i in range(8) if sizes[i]]
    return [sizes[i] for i in keep], [(keep.index(i), keep.index(j))
            for i,j in sorted(edges) if sizes[i] and sizes[j]]

S = 10**27
def randic(N, edges):
    d = [v-1 for v in N]
    for i,j in edges:
        d[i] += N[j]
        d[j] += N[i]
    terms = [(v*(v-1)//2, t*t) for v,t in zip(N,d)]
    terms += [(N[i]*N[j], d[i]*d[j]) for i,j in edges]
    lo = hi = 0
    for w,p in terms:
        z = (w*S)**2
        f = isqrt(z//p)
        lo += f
        hi += f + (f*f*p != z)
    return lo, hi

def positives(M):
    count = 0
    while M:
        n = len(M)
        i = next((i for i in range(n) if M[i][i]), None)
        if i is not None:
            p = M[i][i]
            count += p > 0
            keep = [j for j in range(n) if j != i]
            M = [[(1 if p>0 else -1)*(p*M[u][v]-M[u][i]*M[i][v])
                  for v in keep] for u in keep]
        else:
            pair = next(((i,j) for i in range(n) for j in range(i)
                         if M[i][j]), None)
            if pair is None:
                break
            i,j = pair
            p = M[i][j]
            count += 1
            keep = [u for u in range(n) if u not in pair]
            M = [[(1 if p>0 else -1)*(p*M[u][v]-M[u][i]*M[j][v]
                                      -M[u][j]*M[i][v])
                  for v in keep] for u in keep]
        g = gcd(*(x for row in M for x in row))
        if g > 1:
            M = [[x//g for x in row] for row in M]
    return count

T = 10**9
def theta(N, edges, b):
    # Integer congruence test for the seed quotient of A+I at t/T.
    def above(t):
        M = [[0]*len(N) for _ in N]
        for i,v in enumerate(N):
            M[i][i] = v*(T*v-t)
        for i,j in edges:
            M[i][j] = M[j][i] = T*N[i]*N[j]
        return positives(M) >= 2
    lo, hi = b*T-1, sum(N)*T
    while hi-lo > 1:
        mid = (lo+hi)//2
        if above(mid):
            lo = mid
        else:
            hi = mid
    return lo, hi

def micro(lo, hi, scale):
    return (lo*10**6//scale, -((-hi*10**6)//scale))

cases = [(1,b,r,b-r) for b in (4,32,256,4096) for r in (1,b//2)]
cases += [(1,b,1,1) for b in (32,256,4096)]
cases += [(3,32,16,16), (3,32,1,31), (8,256,7,3)]
print("Intervals in millionths; gaps use the common seed theta=lambda2+1.")
print("(a,b,r,s) | smaller R | seed gap | switch gap")
for a,b,r,s in cases:
    seed = cells(a,b,r,s,False)
    U = randic(*seed)
    V = randic(*cells(a,b,r,s,True))
    l,u = theta(*seed,b)
    who = "seed" if U[1]<V[0] else "switch" if V[1]<U[0] else "unresolved"
    gaps = [micro(L-u*(S//T), H-l*(S//T), S) for L,H in (U,V)]
    k,h = b+2*a,r+s
    assert u*k < T*(k*k-a*h)
    assert 5*(k-1)*(k*S-min(U[0],V[0])) < 3*a*h*S
    print((a,b,r,s), who, *gaps, sep=" | ")
```
