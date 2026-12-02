```python
from collections import Counter, defaultdict
from fractions import Fraction
import sympy as sp

a,b,c,d,e,f = X = sp.symbols("a b c d e f")
p03, p05, p07 = (a+c)/b, (c+e)/d, (1+e)/f
p14 = (b+c)/a
p16, p36 = (d+e*p14)/c, (d*p03+e)/c
variables = ((1+p07*p16)/e, (p03+p05)/c, (p03+p07*p36)/e)
denoms = (a*c*e*f, b*c*d, b*c*e*f)

# Six base-128 digits encode numerator exponents. At most 33 factors
# contribute at most 2 per digit, so integer addition has no carries.
tags = []
for v, D in zip(variables, denoms):
    terms = sp.Poly(sp.cancel(v*D), *X).terms()
    layers = [[], [], []]
    assert max(h[0]+2*h[1]+h[5] for h,k in terms) == 2
    for h,k in terms:
        deficit = 2-h[0]-2*h[1]-h[5]
        assert deficit in (0,1,2) and max(h) <= 2
        layers[deficit].append((sum(t << (7*i) for i,t in enumerate(h)), int(k)))
    tags.append(layers)

def accumulate(dest, src, terms):
    for h,k in src.items():
        for u,v in terms:
            dest[h+u] += k*v

def experiment(m):
    # States: deficit 0, deficit 1, one deficit-2 choice, two deficit-1 choices.
    states = [{0:1}, {}, {}, {}]
    for r, (top,one,two) in zip((m,2*m,m+1), tags):
        for _ in range(r):
            new = [defaultdict(int) for _ in range(4)]
            for dest,src in zip(new,states):
                accumulate(dest,src,top)
            accumulate(new[1],states[0],one)
            accumulate(new[2],states[0],two)
            accumulate(new[3],states[1],one)
            states = new

    shift = (m,3*m+1,4*m+1,2*m,2*m+1,2*m+1)
    slices = defaultdict(lambda: [{},{}])
    for i,table in enumerate(states[2:]):
        for h,k in table.items():
            A,B,q,D,E,F = [((h >> (7*j)) & 127)-s for j,s in enumerate(shift)]
            assert A+2*B+F == -m-3
            slices[A,B,D,E,F][i][q] = k

    counts, mode_dist = Counter(), Counter()
    best, failures = {}, {}
    for key,(T,U) in sorted(slices.items()):
        qs = T.keys() | U.keys()
        lo,hi = min(qs),max(qs)
        x = [T.get(q,0) for q in range(lo,hi+1)]
        y = [U.get(q,0) for q in range(lo,hi+1)]
        z = [i+j for i,j in zip(x,y)]
        mixed = bool(T and U)
        nonprop = mixed and any(i*sum(y) != j*sum(x) for i,j in zip(x,y))
        counts["slices"] += 1
        counts["both_tables"] += mixed
        counts["shared_exponent"] += bool(T.keys() & U.keys())
        counts["nonproportional"] += nonprop
        counts["gapped"] += 0 in z
        if mixed:
            mx,my = max(x),max(y)
            dist = min(abs(i-j) for i,u in enumerate(x) if u == mx
                                for j,v in enumerate(y) if v == my)
            mode_dist[dist] += 1
        for i in range(1,len(z)-1):
            l,v,r = z[i-1:i+2]
            if l*r:
                counts["positive_neighbor_tests"] += 1
                counts["equalities"] += v*v == l*r
                ratio = Fraction(v*v,l*r)
                for name in (("all","nonprop") if nonprop else ("all",)):
                    if name not in best or ratio < best[name][0]:
                        best[name] = (ratio,key,lo+i,(l,v,r),x[i-1:i+2],y[i-1:i+2])
                if v*v < l*r:
                    counts["LC_failures"] += 1
                    failures.setdefault("LC",(key,lo+i,(l,v,r)))
            if max(z[:i]) > v < max(z[i+1:]):
                counts["valley_slices"] += 1
                left = next(j for j in range(i) if z[j]>v)
                right = next(j for j in range(i+1,len(z)) if z[j]>v)
                failures.setdefault("valley",(key,[(lo+j,z[j]) for j in (left,i,right)]))
                break_valley = True
                # Continue testing all LC triples, even on a failing slice.
                break
        else:
            continue
        for j in range(i+1,len(z)-1):
            l,v,r = z[j-1:j+2]
            if l*r:
                counts["positive_neighbor_tests"] += 1
                counts["equalities"] += v*v == l*r
                if v*v < l*r:
                    counts["LC_failures"] += 1
                    failures.setdefault("LC",(key,lo+j,(l,v,r)))
    print("m =",m,dict(counts))
    print("minimum distance between table mode sets:",dict(sorted(mode_dist.items())))
    print("min R, fixed (a,b,d,e,f), center q, summed triple, one-2 triple, two-1 triple:")
    for name,row in best.items():
        print(name,*row)
    print("failure witnesses:",failures,flush=True)

for m in (2,4,8):
    experiment(m)
```
