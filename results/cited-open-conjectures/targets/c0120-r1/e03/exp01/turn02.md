```python
from fractions import Fraction
from itertools import product
from time import monotonic

def ear_table(p):
    s = tuple(p[i] + p[i-1] for i in range(3))
    shape = tuple(v+1 for v in s)
    stride = (1, shape[0], shape[0]*shape[1])
    size = stride[2]*shape[2]
    mass = 3**sum(p)
    width = (mass.bit_length()+7)//8
    shifts = [8*width*v for v in stride]
    # Kronecker packing: every coefficient is <= mass, so no digit carries.
    G = 1
    for i in range(3):
        for _ in range(p[i]):
            G += (G + (G << shifts[i])) << shifts[(i+1)%3]
    raw = G.to_bytes(width*size, "little")
    g = [int.from_bytes(raw[v:v+width], "little") for v in range(0,len(raw),width)]
    assert sum(g) == mass
    return s, stride, g

def scan(m,h):
    p = (m,m,m+h)
    s, stride, g = ear_table(p)
    lines = holes = triples = dips = equal = full_tests = full_dip_centers = 0
    best_g = best_f = None
    for j in range(3):
        l,r = (j+1)%3,(j+2)%3
        step = stride[j]
        for x,y in product(range(s[l]+1),range(s[r]+1)):
            off = x*stride[l]+y*stride[r]
            row = g[off:off+step*(s[j]+1):step]
            assert len(row) == s[j]+1
            nz = [q for q,v in enumerate(row) if v]
            if not nz:
                continue
            lines += 1
            holes += nz[-1]-nz[0]+1 != len(nz)
            t,u = s[l]-x,s[r]-y
            lift = min(t,u)>=2
            if lift:
                b,c = t//2,u//2
                A = (b+1)*(t-b+1)*(c+1)*(u-c+1)
                B = b*(t-b)*c*(u-c)
            rowbest = None
            for q in range(nz[0]+1,nz[-1]):
                d = row[q-1]*row[q+1]
                if not d:
                    continue
                n = row[q]**2
                triples += 1
                dips += n<d
                equal += n==d
                if rowbest is None or n*rowbest[1]<d*rowbest[0]:
                    rowbest = (n,d,q)
                if lift:
                    full_tests += (s[j]-q)*(t-1)*(u-1)
                    if n<d and n*A<d*B:
                        full_dip_centers += 1
            if rowbest is None:
                continue
            n,d,q = rowbest
            e = [0]*3
            e[j],e[l],e[r] = q,x,y
            if best_g is None or n*best_g[1]<d*best_g[0]:
                best_g = (n,d,(m,h,j,tuple(e)))
            if lift:
                # The varying-height binomial has minimum ratio 1 at lower
                # index zero. Each fixed-height binomial is weakest at its middle.
                N,D = n*A,d*B
                if best_f is None or N*best_f[1]<D*best_f[0]:
                    lower = [0]*3
                    lower[l],lower[r] = b,c
                    k = tuple(lower[i]+p[i]+e[i-1]-e[(i+1)%3] for i in range(3))
                    best_f = (N,D,(m,h,j,tuple(e),k))
    def reduce_best(v):
        return Fraction(v[0],v[1]),v[2]
    return (lines,holes,triples,dips,equal,full_tests,full_dip_centers),reduce_best(best_g),reduce_best(best_f)

start = monotonic()
tot = [0]*7
Gbest = Fbest = None
for m in range(2,17):
    mins = []
    for h in (0,1,3):
        counts,gb,fb = scan(m,h)
        tot = [a+b for a,b in zip(tot,counts)]
        Gbest = gb if Gbest is None else min(Gbest,gb)
        Fbest = fb if Fbest is None else min(Fbest,fb)
        mins.append((h,str(gb[0]),str(fb[0])))
        if counts[1] or counts[3] or counts[-1]:
            print("flag",m,h,counts,gb,fb,flush=True)
    print("m",m,"(h,min_g,min_full_ear)",mins,flush=True)
print("totals (g lines, holed lines, positive-neighbor tests, dips, ties, full ear positive-neighbor tests, surviving dip centers)",tot)
print("global g",Gbest,"global full ear",Fbest,"seconds",round(monotonic()-start,2))
```
