```python
from itertools import product, combinations
from math import comb, prod
from time import monotonic

def shift(K):
    return tuple(k+1 for k in K)

def children(K):
    L, R = K[:-1], K[1:]
    return L, shift(R), R, shift(L), shift(K[1:-1])

def entry(n, z):
    # At a+b=1, ab=z, a paired factor is x^2+n*x+v.
    a,b,c,d = 1,0,0,0
    for h in range(1, (n+1)//2):
        v = h*(n-h) + (n-2*h)**2*z
        a,b,c,d = v*a, v*b+n*a, v*c+n*b+a, v*d+n*c+b
    if n % 2 == 0:
        k = n//2
        a,b,c,d = k*a, k*b+a, k*c+b, k*d+c
    return a,b,c,d

def dj(A,B,C,D,E):
    a,b,c,d = A
    f,g,h,i = B
    j,k,l,m = C
    n,o,p,q = D
    u,v,w,y = E
    # Each numerator is exactly divisible by u by Desnanot-Jacobi.
    s = (a*f-j*n)//u
    t = (a*g+b*f-j*o-k*n-v*s)//u
    e = (a*h+b*g+c*f-j*p-k*o-l*n-v*t-w*s)//u
    F = (a*i+b*h+c*g+d*f-j*q-k*p-l*o-m*n-v*e-w*t-y*s)//u
    return s,t,e,F

def interpolate(xs, vals):
    # Newton divided differences are integral for a polynomial in Z[z].
    line = vals[:]
    newton = [line[0]]
    for k in range(1,len(xs)):
        if xs[-1]-xs[0] == len(xs)-1:
            line = [(b-a)//k for a,b in zip(line,line[1:])]
        else:
            line = [(b-a)//(xs[i+k]-xs[i])
                    for i,(a,b) in enumerate(zip(line,line[1:]))]
        newton.append(line[0])
    coeff = [newton[-1]]
    for i in range(len(xs)-2,-1,-1):
        v = xs[i]
        coeff = ([newton[i]-v*coeff[0]] +
                 [a-v*b for a,b in zip(coeff,coeff[1:])] + [coeff[-1]])
    return coeff

def run(r):
    start = monotonic()
    keys = list(product((1,2),(1,3,7),(1,3,7)))
    targets = [tuple(s+j+g*(j>=r//3)+h*(j>=2*r//3) for j in range(r))
               for s,g,h in keys]
    R = r*(r-1)//2
    deg = [R+sum(K)-r for K in targets]
    need = [set() for _ in range(r+1)]
    need[r].update(targets)
    for k in range(r,1,-1):
        for K in need[k]:
            A,B,C,D,E = children(K)
            need[k-1].update((A,B,C,D))
            need[k-2].add(E)
    levels = [sorted(L) for L in need]
    ix = [{K:i for i,K in enumerate(L)} for L in levels]
    graph = [[] for _ in levels]
    for k in range(2,r+1):
        for K in levels[k]:
            A,B,C,D,E = children(K)
            graph[k].append((ix[k-1][A],ix[k-1][B],ix[k-1][C],
                             ix[k-1][D],ix[k-2][E]))
    def evaluate(z):
        old = [(1,0,0,0)]
        cur = [entry(n,z) for n, in levels[1]]
        for k in range(2,r+1):
            old,cur = cur,[dj(cur[a],cur[b],cur[c],cur[d],old[e])
                            for a,b,c,d,e in graph[k]]
        return [cur[ix[r][K]] for K in targets]

    xs, values = [], []
    z = 0
    # One extra node for an exact independent interpolation check.
    while len(xs) < max(deg)//2+2:
        try:
            v = evaluate(z)
        except ZeroDivisionError:
            print("skipping singular interpolation node",r,z,flush=True)
        else:
            xs.append(z)
            values.append(v)
        z += 1
        if len(xs) and len(xs)%50 == 0:
            print("rank",r,"interpolation nodes",len(xs),
                  "elapsed",round(monotonic()-start,1),flush=True)

    pos = zero = neg = full = rising = 0
    for i,K in enumerate(targets):
        endpoint = [prod(v-u for u,v in combinations(K,2)),0,0,0]
        for k in K:
            for j in range(1,k):
                endpoint = [j*val + (endpoint[t-1] if t else 0)
                            for t,val in enumerate(endpoint)]
        for t in range(4):
            m = deg[i]-t
            d = m//2
            e = interpolate(xs[:d+1],[v[i][t] for v in values[:d+1]])
            check = 0
            for c in reversed(e):
                check = check*xs[-1]+c
            assert check == values[-1][i][t]
            ordinary = [sum(e[j]*comb(m-2*j,p-j) for j in range(p+1))
                        for p in range(d+1)]
            assert ordinary[0] == endpoint[t]
            pos += sum(c>0 for c in ordinary)
            zero += ordinary.count(0)
            neg += sum(c<0 for c in ordinary)
            full += m+1
            rising += int(all(a<b for a,b in zip(ordinary,ordinary[1:])))
            for p,c in enumerate(ordinary):
                if c<0:
                    print("CANDIDATE",tuple(range(r)),K,(r+t,p,m-p),c,flush=True)
                    return False
            if r==14 and keys[i]==(1,3,7) and t==3:
                p=m//4
                print("sample I,K,exponents,coefficient:",
                      tuple(range(r)),K,(r+t,p,m-p),ordinary[p],flush=True)
    print("rank",r,"minors",len(targets),"layers",4*len(targets),
          "midpoint scan (+,0,-)",(pos,zero,neg),"full by symmetry",full,
          "layers strictly rising to midpoint",rising,
          "seconds",round(monotonic()-start,2),flush=True)
    return True

for r in (13,14):
    if not run(r):
        break
```
