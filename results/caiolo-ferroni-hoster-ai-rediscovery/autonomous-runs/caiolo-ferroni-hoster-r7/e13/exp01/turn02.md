```python
from math import comb, gcd
from functools import cache
from fractions import Fraction
from collections import Counter

print("Starting exact projective-pair search", flush=True)

@cache
def G(n,i,q):
    if i == 0 or i == n:
        return 1
    return G(n-1,i-1,q) + q**i * G(n-1,i,q)

def finish(rows,r,aug):
    # Propositions 4.6-4.7: multiply each lower row by
    # (-1)^(gap+1) * (1 + ... + x^(gap-1+aug)).
    d = r-1+aug
    out = [0]*(d+1)
    for j in range(r):
        row = rows[j]
        width = r-j+aug
        sign = 1 if (r-j)%2 else -1
        window = 0
        for i in range(d+1):
            if i <= j:
                window += row[i]
            if 0 <= i-width <= j:
                window -= row[i-width]
            out[i] += sign*window
    return tuple(out)

@cache
def boolean(j):
    if j == 0:
        return (1,)
    return finish([[comb(j,i)*c for c in boolean(i)] for i in range(j)],j,1)

def gamma(H):
    assert H == H[::-1]
    d = len(H)-1
    g = []
    for i in range(d//2+1):
        g.append(H[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

def family(q,p,L=10):
    pairs = sorted(((u,v) for u in range(7) for v in range(7)), key=sum)
    pts, below, span = {}, {}, {}
    for t in pairs:
        u,v = t
        pts[t] = n = (q**u-1)//(q-1)+(p**v-1)//(p-1)
        below[t] = [((i,h),G(u,i,q)*G(v,h,p))
                    for i in range(u+1) for h in range(v+1) if (i,h)!=t]
        c = [comb(n,j) for j in range(L)]
        for s,w in below[t]:
            for j in range(sum(s),L):
                c[j] -= w*span[s][j]
        assert min(c)>=0 and not any(c[:u+v])
        span[t] = c
    for k in range(1,5):
        sat = {}
        for t in pairs:
            u,v = t
            h,n = u+v,pts[t]
            full = min(n,h+k)
            needF = n-h>=k and full<L
            needH = min(u,v)>=2 and full>=5
            if not (needF or needH):
                continue
            low = [0]*L
            for s,w in below[t]+[(t,1)]:
                z = sum(s)
                for j in range(z,min(L,z+k)):
                    low[j] += w*span[s][j]
            rows = [[cnt*c for c in boolean(j)] for j,cnt in enumerate(low)]
            for s,w in below[t]:
                if s in sat:
                    j = sum(s)+k
                    for i,c in enumerate(sat[s]):
                        rows[j][i] += w*c
            if needF:
                sat[t] = finish(rows,full,1)
            if needH:
                for r in range(5,min(L,full)+1):
                    yield (u,v,q,p,k,r),gamma(finish(rows,r,0))

def prim(a):
    while a and not a[-1]:
        a.pop()
    d = gcd(*a)
    return [v//d for v in a]

def remainder(a,b):
    while len(a)>=len(b):
        shift = len(a)-len(b)
        c = a[-1] if b[-1]>0 else -a[-1]
        a = [v*abs(b[-1]) for v in a]
        for j,w in enumerate(b):
            a[j+shift] -= c*w
        a = prim(a)
    return a

def sturm(g):
    a = prim(list(g))
    b = prim([i*a[i] for i in range(1,len(a))])
    chain = [a]
    while b:
        chain.append(b)
        a,b = b,[-v for v in remainder(a,b)]
    def V(xs):
        signs = [v>0 for v in xs if v]
        return sum(i!=j for i,j in zip(signs,signs[1:]))
    return (len(chain[0])-len(chain[-1]),
            V([(-1)**(len(f)-1)*f[-1] for f in chain]),
            V([f[0] for f in chain]),V([f[-1] for f in chain]))

assert sturm((1,3,3,1)) == (1,1,0,0)
assert sturm((1,0,1)) == (2,1,1,1)
fields = sorted({(2**m,2**(s*m)) for m in (1,2,3,4,8) for s in (1,2,3,4)}
                | {(2,3),(3,3),(3,5),(3,7),(4,7),(5,5),(5,9),(7,11),(9,27)})
probes = {5:[(1,4)],6:[(25,256)],7:[(11,256),(19,32)],8:[(5,256),(1,4)],
          9:[(9,2048),(17,128),(31,32)],10:[(9,2048),(19,256),(7,16)]}
hist,miss = Counter(),Counter()
best = {}
for q,p in fields:
    for par,g in family(q,p):
        a,b,_,_,k,r = par
        assert min(g)>0
        if r<=6:
            c,e,f = g
            D = e*e-4*c*f
            ratio = Fraction(e*e,4*c*f)
            if r not in best or ratio<best[r][0]:
                best[r] = (ratio,par,g,D)
            if D<0:
                print("CANDIDATE",par,g,"discriminant",D,flush=True)
                raise SystemExit
        sf,vm,v0,vp = sturm(g)
        hist[(r,sf,vm,v0,vp)] += 1
        if vm-v0!=sf:
            print("CANDIDATE",par,g,"Sturm",(sf,vm,v0,vp),flush=True)
            raise SystemExit
        for i,(n,d) in enumerate(probes[r],1):
            val = sum(c*(-n)**j*d**(len(g)-1-j) for j,c in enumerate(g))
            if (-1)**i*val<=0:
                miss[r,i] += 1
        if par in {(2,2,2,4,1,5),(2,2,2,4,2,6),(4,4,2,2,2,10)}:
            print("example (a,b,q,p,k,R), gamma:",par,g,flush=True)
print("field pairs:",fields)
print("counts (R,squarefree degree,V(-inf),V(0),V(+inf)):",sorted(hist.items()))
print("failed separator signs by (rank,probe index):",sorted(miss.items()))
for r,(ratio,par,g,D) in sorted(best.items()):
    print("minimum normalized discriminant ratio at rank",r,":",ratio,par,"gamma",g,"D",D)
```
