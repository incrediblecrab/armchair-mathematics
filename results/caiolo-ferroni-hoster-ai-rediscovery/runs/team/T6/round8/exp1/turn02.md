```python
from itertools import product, accumulate
from math import comb, gcd
from fractions import Fraction as Q
from time import monotonic

start = monotonic()
pairs = [(3, 3), (3, 4), (4, 4)]
B = [[comb(i, j) for j in range(i+1)] for i in range(39)]
results, gaps, certificates = {}, {}, {}
scale = 10**9

def compute(shared):
    k = 1 if shared else 2
    p2 = 1 if shared else 2
    def rank(c, a, b, mask):
        marks = mask | (1 if a >= 2 else 0) | (p2 if b >= 2 else 0)
        return (a > 0) + (b > 0) + min(2, c + marks.bit_count())

    states = {}
    for c, a, b, mask in product(range(31-k), range(5), range(5), range(1 << k)):
        s = c, a, b, mask
        r = rank(*s)
        if ((c and rank(c-1,a,b,mask) != r) or (a and rank(c,a-1,b,mask) != r)
            or (b and rank(c,a,b-1,mask) != r)
            or any(rank(c,a,b,mask^bit) != r for bit in (1,2) if mask & bit)):
            continue
        d = c+a+b+mask.bit_count()-r
        if not d:
            assert s == (0,0,0,0)
            states[s] = 0, [1]
            continue
        diff = [0]*(d+2)
        for i,j,l in product(range(c+1),range(a+1),range(b+1)):
            w = B[c][i]*B[a][j]*B[b][l]
            sub = mask
            while True:
                val = states.get((i,j,l,sub))
                if val is not None:
                    e,h = val
                    delta = d-e
                    assert delta > 0
                    weight = w if delta & 1 else -w
                    for z,hz in enumerate(h):
                        term = weight*hz
                        diff[z] += term
                        diff[z+delta+1] -= term
                if not sub:
                    break
                sub = (sub-1) & mask
        h = list(accumulate(diff))[:d+1]
        h[d] += (-1)**d
        assert h.pop() == 0 and h == h[::-1] and min(h) > 0
        states[s] = d,h

    for m,(u,v) in product(range(6,31),pairs):
        d,h = states[m-k,u,v,(1<<k)-1]
        assert d == m+u+v-4
        mu = 0
        for c,a,b,sub in product(range(min(4,m-k)+1),range(u+1),range(v+1),range(1<<k)):
            n = c+a+b+sub.bit_count()
            if n == rank(c,a,b,sub):
                mu += (-1)**n*B[m-k][c]*B[u][a]*B[v][b]
        assert mu == h[0]
        D = d-1
        rem, gamma = h.copy(), []
        for j in range(D//2+1):
            g = rem[j]
            gamma.append(g)
            for i,z in enumerate(B[D-2*j]):
                rem[i+j] -= g*z
        assert not any(rem) and min(gamma) >= 0
        results[m,u,v,shared] = h,gamma

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    content = gcd(*a)
    return [v//content for v in a]

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        r = a[:]
        while r and len(r) >= len(b):
            shift = len(r)-len(b)
            lc = abs(b[-1])
            q = r[-1] if b[-1] > 0 else -r[-1]
            common = gcd(lc,q)
            lc, q = lc//common, q//common
            r = [lc*z for z in r]
            for i,z in enumerate(b):
                r[shift+i] -= q*z
            r = primitive(r)
        a,b = b,[-z for z in r]
    def var(values):
        signs = [z > 0 for z in values if z]
        return sum(x != y for x,y in zip(signs,signs[1:]))
    return (len(seq[0])-len(seq[-1]),
            var([p[-1]*(-1)**(len(p)-1) for p in seq]),
            var([p[0] for p in seq]),var([p[-1] for p in seq]))

def sign_at(p,z):
    n = z.numerator
    bits = z.denominator.bit_length()-1
    assert z.denominator == 1 << bits
    h, shift = p[-1], 0
    for i in range(len(p)-2,-1,-1):
        shift += bits
        h = h*n + (p[i] << shift)
    return (h > 0)-(h < 0)

def isolate(g, sf):
    p = [z*(-1)**i for i,z in enumerate(g)]
    # Strict Cauchy bounds for the roots and their reciprocals.
    el = -(1+max(g[1:])//g[0]).bit_length()
    eh = (1+max(g[:-1])//g[-1]).bit_length()
    for divisions in (4,16,64):
        old, s = Q(0), 1
        brackets = []
        for e in range(el,eh+1):
            base = Q(1<<max(e,0),1<<max(-e,0))
            for j in range(divisions if e < eh else 1):
                z = base*(divisions+j)/divisions
                v = sign_at(p,z)
                if v == 0:
                    brackets.append((z,z,0))
                elif s*v < 0:
                    brackets.append((old,z,s))
                old,s = z,v
        if len(brackets) == sf:
            break
    else:
        import sympy as sp
        t = sp.Symbol("t")
        pp = sp.Poly.from_list(list(reversed(p)),gens=t,domain=sp.ZZ).sqf_part()
        iv = pp.intervals(eps=sp.Rational(1,10**35))
        assert len(iv) == sf
        return [(Q(int(a.p),int(a.q)),Q(int(b.p),int(b.q))) for (a,b),_ in iv]

    roots = []
    for lo,hi,s in brackets:
        while (hi-lo)*(1<<65) > lo:
            mid = (lo+hi)/2
            v = sign_at(p,mid)
            if not v:
                lo = hi = mid
            elif v == s:
                lo = mid
            else:
                hi = mid
        roots.append((lo,hi))
    assert all(0 < a <= b for a,b in roots)
    assert all(x[1] < y[0] for x,y in zip(roots,roots[1:]))
    return roots

def enclosure(lo,hi):
    return int(scale*lo//1), -int((-scale*hi)//1)

for shared in (True,False):
    compute(shared)
    print("polynomials ready:", "shared" if shared else "distinct",
          "seconds", round(monotonic()-start,1), flush=True)
    for u,v in pairs:
        for m in range(6,31):
            key = m,u,v,shared
            h,g = results[key]
            while not g[-1]:
                g.pop()
            sf,vm,vz,vp = sturm(g)
            certificates[key] = (len(g)-1,sf,vm,vz,vp)
            if vm-vz != sf:
                print("COUNTEREXAMPLE:",key,"H* ascending",h,"Gamma ascending",g,
                      "(degree,sqfree degree,V(-inf),V(0),V(+inf))",certificates[key],flush=True)
                raise SystemExit
            roots = isolate(g,sf)
            bounds = [(b[0]/a[1],b[1]/a[0]) for a,b in zip(roots,roots[1:])]
            lo,hi = min(x[0] for x in bounds),min(x[1] for x in bounds)
            ids = [i for i,(l,r) in enumerate(bounds) if l <= hi]
            gaps[key] = (lo,hi,ids,roots)
        row = [gaps[m,u,v,shared] for m in range(6,31)]
        best = min(range(25),key=lambda i:row[i][1])
        print("branch",(u,v,shared),"selected (m,gap enclosure *1e9,lower magnitude index):",
              [(m,enclosure(*row[m-6][:2]),[i+1 for i in row[m-6][2]])
               for m in (6,12,18,24,30)],
              "min m",best+6,"successive decreases",
              sum(a[0] > b[1] for a,b in zip(row,row[1:])),
              "two-step decreases",sum(a[0] > b[1] for a,b in zip(row,row[2:])),
              "seconds",round(monotonic()-start,1),flush=True)

print("Sturm tuples (degree,sf,V-,V0,V+):",sorted(set(certificates.values())))
print("distinct negative Gamma roots summed over grid:",sum(v[1] for v in certificates.values()))
for shared in (True,False):
    print("sample (6,3,3,shared=%s) H*, Gamma ascending:"%shared,*results[6,3,3,shared])
for u,v in pairs:
    rows = [(gaps[m,u,v,True],gaps[m,u,v,False]) for m in range(6,31)]
    print((u,v),"shared gap smaller / larger / unresolved:",
          sum(a[1] < b[0] for a,b in rows),sum(a[0] > b[1] for a,b in rows),
          sum(not (a[1] < b[0] or a[0] > b[1]) for a,b in rows))
win = min(gaps,key=lambda k:gaps[k][1])
lo,hi,ids,roots = gaps[win]
print("global min",win,enclosure(lo,hi),"possible minimizers",
      [k for k in gaps if gaps[k][0] <= hi])
for i in ids:
    print("isolating intervals for winning magnitudes",i+1,
          [(str(a),str(b)) for a,b in roots[i:i+2]])
print("pairs changed by moving attachment:",
      sum(results[m,u,v,True] != results[m,u,v,False] for m,(u,v) in product(range(6,31),pairs)))
```
