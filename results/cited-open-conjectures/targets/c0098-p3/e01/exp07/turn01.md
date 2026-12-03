```python
from itertools import combinations
from collections import Counter
from sympy import primerange, divisors, factorint

def search(p):
    n = next(a for a in range(2, p) if pow(a, (p-1)//2, p) == p-1)
    one, zero = (1, 0), (0, 0)

    def mul(x, y):
        a,b = x; c,d = y
        return ((a*c+n*b*d)%p, (a*d+b*c)%p)

    def sub(x, y):
        return ((x[0]-y[0])%p, (x[1]-y[1])%p)

    def div(x, y):
        a,b = y
        k = pow((a*a-n*b*b)%p, -1, p)
        return mul(x, (a*k%p, -b*k%p))

    def power(x, k):
        a = one
        while k:
            if k & 1:
                a = mul(a, x)
            x = mul(x, x)
            k //= 2
        return a

    qs = list(factorint(p+1))
    g = next(g for x in range(p)
             for g in [div((x,1), (x,p-1))]
             if all(power(g,(p+1)//q) != one for q in qs))

    def direction(P, Q):
        v = tuple((b-a)%p for a,b in zip(P,Q))
        k = pow(next(a for a in v if a), -1, p)
        return tuple(a*k%p for a in v)

    def det(P,A,B,C):
        a,b,c = ((Q[0]-P[0],Q[1]-P[1],Q[2]-P[2]) for Q in (A,B,C))
        return (a[0]*(b[1]*c[2]-b[2]*c[1]) -
                a[1]*(b[0]*c[2]-b[2]*c[0]) +
                a[2]*(b[0]*c[1]-b[1]*c[0])) % p

    for m in divisors(p+1):
        d = (p+1)//m
        if not 2 <= d < m or (d%2 and m%2):
            continue
        H = [power(g,d*i) for i in range(m)]
        c = {i:div((2,0),sub(H[i],one)) for i in range(1,m)}
        z = {i:sub(c[i],(p-1,0)) for i in c}
        assert all(a == 0 for a,b in z.values())
        # Coordinates (height/u, real part, coefficient of u), u^2=n.
        layers = {i:[(z[i][1],*mul(c[i],h)) for h in H] for i in c}
        Ks, projections = {}, {}

        def pairK(i,j):
            if (i,j) not in Ks:
                Ks[i,j] = {power(div(sub(mul(c[j],t),c[i]),sub(z[j],z[i])),m)
                           for t in H}
            return Ks[i,j]

        def projection(i,j):
            # Project layer j modulo F_p P, omitting P itself when j=i.
            if (i,j) not in projections:
                P = layers[i][0]
                k = next(k for k in range(3) if P[k])
                inv = pow(P[k],-1,p)
                a,b = [v for v in range(3) if v != k]
                mask = 0
                for Q in layers[j]:
                    if Q != P:
                        h = Q[k]*inv%p
                        x,y = (Q[a]-h*P[a])%p, (Q[b]-h*P[b])%p
                        mask |= 1 << (x*p+y)
                projections[i,j] = mask
            return projections[i,j]

        counts, losses = Counter(), Counter()
        best, arg = None, None
        for half in combinations(range(1,(m-1)//2+1),d//2):
            R = tuple(sorted((*half,*(m-i for i in half),
                              *((m//2,) if d%2 else ()))))
            K = set().union(*(pairK(i,j) for i,j in combinations(R,2)))
            D0 = m + m*len(K-{zero}) + int(zero in K)
            if p <= 31:
                T = [P for i in R for P in layers[i]]
                assert len(set(T)) == p+1
                assert len({direction(P,Q) for P,Q in combinations(T,2)}) == D0
            for i in R:  # multiplication by H is transitive within a layer
                mask = 0
                for j in R:
                    mask |= projection(i,j)
                loss = int(mask.bit_count() == p)
                D = D0-loss
                counts[D] += 1
                losses[loss] += 1
                if best is None or D < best:
                    best, arg = D, (R,i,D0,len(K-{zero}),int(zero in K))
                if p <= 31 or D <= p:
                    P = layers[i][0]
                    S = [Q for j in R for Q in layers[j] if Q != P]
                    directions = {direction(A,B) for A,B in combinations(S,2)}
                    assert len(directions) == D and len(set(S)) == p
                    # An intact layer supplies a triangle; use an off-plane point.
                    j = next(j for j in R if j != i)
                    tetra = (*layers[j][:3],layers[i][1])
                    volume = det(*tetra)
                    assert volume
                    if D <= p:
                        print("COUNTEREXAMPLE",p,n,g,m,d,R,i,P,sorted(S),
                              sorted(directions),tetra,volume,flush=True)
                        return True
        print("p,m,d", (p,m,d), "R",sum(counts.values())//d,
              "Dmin,max",(best,max(counts)), "gap",best-(p+1),
              "loss0,1",(losses[0],losses[1]), "arg(R,i,D0,#K*,has0)",arg,
              flush=True)
    return False

for p in primerange(5,128):
    if search(int(p)):
        break
```
