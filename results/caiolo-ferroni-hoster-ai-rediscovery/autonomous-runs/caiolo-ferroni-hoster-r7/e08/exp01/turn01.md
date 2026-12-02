```python
from functools import cache
from math import comb
from fractions import Fraction

@cache
def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def kernel_term(p, gap, augmented):
    # Propositions 4.6-4.7: signed [gap+1]_x for F*, signed [gap]_x for H*.
    width = gap + int(augmented)
    sign = 1 if gap % 2 else -1
    a = [0] * (len(p) + width - 1)
    for i, v in enumerate(p):
        for j in range(width):
            a[i+j] += sign*v
    return tuple(a)

@cache
def boolean_F(j):
    if not j:
        return (1,)
    p = [0]*(j+1)
    for i in range(j):
        for l, v in enumerate(kernel_term(boolean_F(i), j-i, True)):
            p[l] += C(j,i)*v
    return tuple(p)

@cache
def saturated_F(k, h, t):
    # Lower interval of H union T: L(U_{k,h}) times a Boolean lattice of rank t.
    a = [0]*(k+t+1)
    for i in range(k):
        for j in range(t+1):
            w = C(h,i)*C(t,j)
            for l, v in enumerate(kernel_term(boolean_F(i+j), k+t-i-j, True)):
                a[l] += w*v
    for j in range(t):
        for l, v in enumerate(kernel_term(saturated_F(k,h,j), t-j, True)):
            a[l] += C(t,j)*v
    return tuple(a)

def gamma(p):
    assert p == p[::-1]
    d = len(p)-1
    g = []
    for i in range(d//2+1):
        g.append(p[i]-sum(v*C(d-2*j,i-j) for j,v in enumerate(g)))
    return tuple(g)

@cache
def regular(r, j):
    return gamma(kernel_term(boolean_F(j), r-j, False))

@cache
def uniform(r, n):
    return tuple(sum(C(n,j)*regular(r,j)[i] for j in range(r))
                 for i in range((r-1)//2+1))

@cache
def correction_by_outside(r, k, h, t):
    sat = gamma(kernel_term(saturated_F(k,h,t), r-k-t, False))
    return tuple(a-sum(C(h,j)*regular(r,j+t)[i] for j in range(k,r-t))
                 for i,a in enumerate(sat))

def delta(r, n, k, h):
    return tuple(sum(C(n-h,t)*correction_by_outside(r,k,h,t)[i]
                     for t in range(r-k)) for i in range((r-1)//2+1))

assert uniform(3,4) == (3,5)
assert uniform(5,5) == (1,22,16)
for r in range(5,13):
    for h in range(r,r+4):
        assert delta(r,h+3,r-1,h) == tuple(-v for v in uniform(r,h))

def disc(g):
    a,b,c = g
    return b*b-4*a*c

for r in (5,6):
    d = r-1
    # Fixed negative probe is an additional test of compatibility across block sizes.
    q = 4 if r == 5 else 8
    stats = dict(shapes=0, positive_multiplicities=0, negative_disc_shapes=0,
                 repeated_shapes=0, nonpositive_coefficient_shapes=0, probe_failures=0)
    near = None
    hits = []
    for n in range(r+1,61):
        U = uniform(r,n)
        for k in range(1,r-1):
            for h in range(k+1,n-r+k+1):
                G = tuple(u+v for u,v in zip(U,delta(r,n,k,h)))
                assert min(G)>0
                for b in range(r, min(n-1,n-h+k-1)+1):
                    # Every high block has <=k-1 points in H. Its d-subsets
                    # are disjoint from those of every other high block.
                    # For each a, count d-subsets with <=a points in H;
                    # a high block uses the fewest when its overlap is maximal.
                    z = k-1
                    cap = used = 0
                    M = C(n,d)
                    for a in range(k):
                        cap += C(h,a)*C(n-h,d-a)
                        used += C(z,a)*C(b-z,d-a)
                        if used:
                            M = min(M,cap//used)
                    if max(2*b-n,2*(b-z)-(n-h)) > r-2:
                        M = min(M,1)
                    if not M:
                        continue
                    V = uniform(r,b)
                    stats["shapes"] += 1
                    stats["positive_multiplicities"] += M
                    end = tuple(x-M*y for x,y in zip(G,V))
                    if min(end)<=0:
                        stats["nonpositive_coefficient_shapes"] += 1
                    probe = lambda g: q*q*g[0]-q*g[1]+g[2]
                    if max(probe(G),probe(end))>=0:
                        stats["probe_failures"] += 1
                    A = disc(V)
                    B = 4*(G[0]*V[2]+G[2]*V[0])-2*G[1]*V[1]
                    candidates = {0,M}
                    if A>0:
                        j = (-B)//(2*A)
                        candidates.update(max(0,min(M,m)) for m in (j,j+1))
                    D,m = min((disc(tuple(x-m*y for x,y in zip(G,V))),m)
                              for m in candidates)
                    if D<0:
                        stats["negative_disc_shapes"] += 1
                        if len(hits)<5:
                            hits.append((n,k,h,b,m,M,G,V,D))
                    elif D==0:
                        stats["repeated_shapes"] += 1
                    if min(end)>0:
                        for m0 in candidates:
                            g = tuple(x-m0*y for x,y in zip(G,V))
                            v = Fraction(disc(g),g[1]**2)
                            if near is None or v<near[0]:
                                near = (v,(n,k,h,b,m0),g)
    print("rank",r,"n<=60",stats,flush=True)
    print("smallest D/gamma1^2 among examined endpoint/vertex probes:",near)
    print("relaxed hits (not matroids without a packing):",hits,flush=True)
```
