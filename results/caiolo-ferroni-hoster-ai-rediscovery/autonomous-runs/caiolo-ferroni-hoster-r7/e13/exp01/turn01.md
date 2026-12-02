```python
from pathlib import Path
from tempfile import mkdtemp
work = Path(mkdtemp(prefix="pgpair_", dir="."))
source = r'''
from functools import cache
from math import comb, gcd

@cache
def gaussian(n, h, q):
    if h < 0 or h > n:
        return 0
    if h == 0 or h == n:
        return 1
    return gaussian(n-1,h-1,q) + q**h * gaussian(n-1,h,q)

def finish(rows, R, augmented):
    # Propositions 4.6-4.7. rows[j] sums F*_[0,w] over rank-j flats.
    last = R if augmented else R-1
    out = [0]*(last+1)
    for j in range(R):
        gap = R-j
        width = gap + int(augmented)
        sign = 1 if gap % 2 else -1
        window = 0
        row = rows[j]
        for i in range(last+1):
            if i <= j:
                window += row[i]
            if 0 <= i-width <= j:
                window -= row[i-width]
            out[i] += sign*window
    return out

@cache
def booleanF(j):
    if j == 0:
        return (1,)
    rows = [[comb(j,i)*x for x in booleanF(i)] for i in range(j)]
    return tuple(finish(rows,j,True))

def gamma(H):
    d = len(H)-1
    assert H == H[::-1]
    g = []
    for i in range(d//2+1):
        g.append(H[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

def family(q,p,A=6,B=6,K=(1,2,3,4),L=10,rlo=5):
    pairs = sorted(((u,v) for u in range(A+1) for v in range(B+1)),key=sum)
    points = {}
    subs = {}
    span = {}
    for u,v in pairs:
        t = (u,v)
        points[t] = n = (q**u-1)//(q-1)+(p**v-1)//(p-1)
        subs[t] = [( (i,l), gaussian(u,i,q)*gaussian(v,l,p))
                   for i in range(u+1) for l in range(v+1) if (i,l)!=t]
        c = [comb(n,j) for j in range(L)]
        for s,w in subs[t]:
            for j in range(sum(s),L):
                c[j] -= w*span[s][j]
        assert min(c)>=0 and not any(c[:u+v])
        span[t] = c
    result = {}
    for k in K:
        satF = {}
        for t in pairs:
            u,v = t
            h = u+v
            n = points[t]
            full = min(n,h+k)
            needF = n-h >= k and full < L
            needH = u>=2 and v>=2 and full>=rlo
            if not (needF or needH):
                continue
            low = [0]*L
            for s,w in subs[t]+[(t,1)]:
                z = sum(s)
                for j in range(z,min(L,z+k)):
                    low[j] += w*span[s][j]
            rows = [[count*x for x in booleanF(j)] for j,count in enumerate(low)]
            for s,w in subs[t]:
                if s in satF:
                    j = sum(s)+k
                    for i,x in enumerate(satF[s]):
                        rows[j][i] += w*x
            if needF:
                satF[t] = finish(rows,full,True)
            if needH:
                for R in range(rlo,min(full,L)+1):
                    result[u,v,k,R] = gamma(finish(rows,R,False))
    return result

def primitive(f):
    f = list(f)
    while f and not f[-1]:
        f.pop()
    if not f:
        return []
    d = gcd(*f)
    return [v//d for v in f]

def rem(a,b):
    # Positive scaling at each step preserves the sign of the Sturm remainder.
    while len(a)>=len(b):
        shift = len(a)-len(b)
        c = a[-1] if b[-1]>0 else -a[-1]
        a = [v*abs(b[-1]) for v in a]
        for i,w in enumerate(b):
            a[i+shift] -= c*w
        a = primitive(a)
    return a

def sturm(g):
    a = primitive(g)
    assert a and a[0]!=0
    b = primitive([i*a[i] for i in range(1,len(a))])
    chain = [a]
    while b:
        chain.append(b)
        a,b = b,[-v for v in rem(a,b)]
    def variations(xs):
        signs = [v>0 for v in xs if v]
        return sum(s!=t for s,t in zip(signs,signs[1:]))
    return (len(chain[0])-len(chain[-1]),
            variations([f[-1]*(-1)**(len(f)-1) for f in chain]),
            variations([f[0] for f in chain]),
            variations([f[-1] for f in chain]))

def homogenized(g,num,den):
    return sum(c*num**i*den**(len(g)-1-i) for i,c in enumerate(g))

probes = {5:[(1,4)],6:[(25,256)],7:[(11,256),(19,32)],
          8:[(5,256),(1,4)],9:[(9,2048),(17,128),(31,32)],
          10:[(9,2048),(19,256),(7,16)]}
'''
(work/"pg.py").write_text(source)
exec(source)
from fractions import Fraction
from collections import Counter
assert sturm([1,3,3,1]) == (1,1,0,0)
assert sturm([1,0,1]) == (2,1,1,1)
fields = sorted({(2**m,2**(s*m)) for m in (1,2,3,4,8) for s in (1,2,3,4)}
                | {(2,3),(3,3),(3,5),(3,7),(4,7),(5,5),(5,9),(7,11),(9,27)})
print("module:",work/"pg.py","field pairs:",fields,flush=True)
counts, roots, probe_misses = Counter(), Counter(), Counter()
nearest = {}
examples = {(2,2,2,4,1,5),(3,2,2,4,1,6),(4,4,2,2,2,10)}
for q,p in fields:
    for (a,b,k,R),g in family(q,p).items():
        par = (a,b,q,p,k,R)
        if par in examples:
            print("example (a,b,q,p,k,R), gamma:", par,g)
        counts[R] += 1
        assert min(g)>0
        if R<=6:
            c0,c1,c2 = g
            delta = c1*c1-4*c0*c2
            ratio = Fraction(c1*c1,4*c0*c2)
            if R not in nearest or ratio<nearest[R][0]:
                nearest[R] = (ratio,par,g,delta)
            if delta<0:
                print("CANDIDATE:",par,g,delta,flush=True)
                raise SystemExit
        sqdeg,vm,v0,vp = sturm(g)
        roots[R,sqdeg,vm,v0,vp] += 1
        if vm-v0!=sqdeg:
            print("CANDIDATE:",par,g,(sqdeg,vm,v0,vp),flush=True)
            raise SystemExit
        if any((-1)**i*homogenized(g,-n,d)<=0
               for i,(n,d) in enumerate(probes[R],1)):
            probe_misses[R] += 1
print("counts:",sorted(counts.items()))
print("histogram (R,squarefree degree,V(-inf),V(0),V(+inf)):",sorted(roots.items()))
print("prior separator misses:",sorted(probe_misses.items()))
for R,(ratio,par,g,delta) in sorted(nearest.items()):
    print("minimum gamma1^2/(4 gamma0 gamma2):",R,par,ratio,"gamma",g,"discriminant",delta)
```
