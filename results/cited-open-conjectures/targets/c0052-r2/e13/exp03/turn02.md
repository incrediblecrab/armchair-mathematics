```python
from math import comb, factorial, gcd
from functools import cache
from collections import defaultdict

# Full forest substitution, without the (y-z)^13 truncation.
# F[i][j] counts x^(2i+1)y^(2j)z^(p-2i-2j) at even prefix size p.
# Invert the forest map using x=A-uBC, y=B-uAC, z=C-uAB.
# Its Jacobian determinant is 1-u^2(A^2+B^2+C^2)-2u^3 ABC.
@cache
def factors(r, h, parity):
    result = []
    for k in range(129):
        target = 2*k + parity + r - 2*h
        if target < 0:
            result.append((0, 0))
        else:
            result.append((comb(target+h, h),
                           comb(target+h-1, h-1) if h else 0))
    return result

def block(F, p, r):
    n = (p+r)//2
    out = [[0]*(n-i+1) for i in range(n+1)]
    if r == 2:
        for i, row in enumerate(F):
            x = 2*i+1
            X = x*(x-1)//2
            K = len(row)-1
            same, up = out[i], out[i+1]
            for j, v in enumerate(row):
                if not v:
                    continue
                y, z = 2*j, 2*(K-j)
                same[j] += v*(x*y+x+y)
                same[j+1] += v*(x*z+x+z)
                up[j] += v*(y*z+y+z)
                if i:
                    out[i-1][j+1] += v*X
                if y:
                    up[j-1] += v*(y*(y-1)//2)
                if z:
                    up[j+1] += v*(z*(z-1)//2)
    else:
        for hx in range(r+1):
            X = factors(r,hx,1)
            for hy in range(r-hx+1):
                hz = r-hx-hy
                Y, Z = factors(r,hy,0), factors(r,hz,0)
                di, dj = r//2-hx, r//2-hy
                for i, row in enumerate(F):
                    bx, dx = X[i]
                    if not bx:
                        continue
                    dest, K = out[i+di], len(row)-1
                    for j in range(max(0,-dj), K+1-max(0,hz-r//2)):
                        by, dy = Y[j]
                        bz, dz = Z[K-j]
                        w = bx*(by*bz-dy*dz)-dx*(dy*bz+by*dz+2*dy*dz)
                        dest[j+dj] += w*row[j]
    assert (p+2*r+1)*sum(map(sum,out)) == (p+1)*comb(p+2*r+1,r)*sum(map(sum,F))
    return out

@cache
def gamma_column(d, k):
    return tuple(comb(d-2*j,k-j) for j in range(k))

def gamma(P):
    assert P == P[::-1] and P[0] > 0
    d = len(P)-1
    G = []
    for k in range(d//2+1):
        G.append(P[k]-sum(a*b for a,b in zip(G,gamma_column(d,k))))
    assert min(G) >= 0
    while not G[-1]:
        G.pop()
    return G

def variations(V):
    last = changes = 0
    for v in V:
        if v:
            s = 1 if v>0 else -1
            changes += bool(last and s != last)
            last = s
    return changes

def isolate(G):
    # Isolate all distinct negative gamma roots. Map w>0 to u=w/(1+w).
    # Bernstein coefficients of (1-u)^h G(-u/(1-u)), scaled by h!.
    h = len(G)-1
    g = gcd(*G)
    B = [(-1)**j*(a//g)*factorial(j)*factorial(h-j) for j,a in enumerate(G)]
    stack = [(B,0,0)]
    roots = []
    unresolved = []
    while stack:
        V, a, level = stack.pop()
        v = variations(V)
        if v == 0:
            continue
        if v == 1:
            roots.append((a,a+1,level))
            continue
        if level == 120:
            unresolved.append((a,level,v))
            continue
        # Exact midpoint subdivision. Both children are scaled by 2^h.
        L, R = [], []
        for j in range(h,-1,-1):
            L.append(V[0]<<j)
            R.append(V[-1]<<j)
            if j:
                V = [x+y for x,y in zip(V,V[1:])]
        if not L[-1]:
            roots.append((2*a+1,2*a+1,level+1))
        stack.append((R[::-1],2*a+1,level+1))
        stack.append((L,2*a,level+1))
    return roots, unresolved

stats = defaultdict(lambda: [0,0,0,0,0,0])
first_miss = []
def check(F, order, a, b):
    N = 2*a+8*b
    for i in range((N+7)//8,N//3+1):
        P = F[i]
        assert len(P) == N//2-i+1
        G = gamma(P)
        h, d = len(G)-1, len(P)-1
        intervals, unresolved = isolate(G)
        if unresolved or len(intervals) != h:
            if not first_miss:
                first_miss.append((order,a,b,i,P,unresolved,len(intervals)))
                print("first incomplete isolation:",first_miss,flush=True)
            continue
        # Each of these h roots lifts to two distinct negative row roots.
        # The remaining factor is (1+t)^(d-2h).
        t = stats[order,a]
        t[0] += 1
        t[1] += h
        t[2] += d
        t[3] += d-2*h
        t[4] = max(t[4],max((z for _,_,z in intervals),default=0))
        t[5] = max(t[5],d-2*h)
        if (order,a,b,i) == ("2->8",16,1,12):
            C = tuple((-1)**k*sum((1<<(d-2*j))*G[j]*comb(j,k)
                                   for j in range(k,h+1)) for k in range(7))
            assert C == (1058896026807901076041605193935762720,
                         -2181725580543317602239539826520531056,
                         1420475889075122508438259622024330192,
                         -301645848886427967778124609923946448,
                         10391832925507111679174299595402832,0,0)
            print("cross-checked example P, primitive G, dyadic intervals "
                  "(left,right,log2 denominator) for u=w/(1+w):",
                  P,[v//gcd(*G) for v in G],intervals,flush=True)

As = (16,32,64)
F = [[1]]
for a in range(1,65):
    F = block(F,2*(a-1),2)
    if a in As:
        T = F
        for b in range(1,17):
            T = block(T,2*a+8*(b-1),8)
            check(T,"2->8",a,b)
        print("completed forward a",a,stats["2->8",a],flush=True)

F = [[1]]
for b in range(1,17):
    F = block(F,8*(b-1),8)
    T = F
    for a in range(1,65):
        T = block(T,8*b+2*(a-1),2)
        if a in As:
            check(T,"8->2",a,b)
    if b%4 == 0:
        print("completed reverse through b",b,flush=True)

print("by (order,a): rows certified, isolated gamma roots, sum row degrees, "
      "total multiplicity at -1, max dyadic depth, max multiplicity at -1")
for k,v in sorted(stats.items()):
    print(k,v)
print("any incomplete isolation:",bool(first_miss))
```
