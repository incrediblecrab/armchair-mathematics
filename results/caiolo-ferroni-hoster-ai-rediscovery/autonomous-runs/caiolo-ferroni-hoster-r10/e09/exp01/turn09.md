```python
from collections import Counter
from itertools import combinations, product
from math import comb, prod
import sympy as sp

x = sp.Symbol("x")
n = 14
A = (1 << 8) - 1
B = ((1 << n) - 1) ^ A
cuts = (sp.Rational(-7,1024), sp.Rational(-11,128), sp.Rational(-1,2))

def variations(signs):
    nonzero = [s for s in signs if s]
    return sum(a != b for a,b in zip(nonzero,nonzero[1:]))

def sturm(p):
    seq = p.sqf_part().sturm()
    return (p.sqf_part().degree(),
            variations([sp.sign(v.LC())*(-1)**v.degree() for v in seq]),
            variations([sp.sign(v.eval(0)) for v in seq]),
            variations([sp.sign(v.LC()) for v in seq]))

for name,lines in (("concentrated",(7,56)),("split",(7,7<<8))):
    E = A|B
    atoms = tuple(1<<i for i in range(n))
    planes = {A,B}
    for l in lines:
        side = A if l&A else B
        planes.update(l|i for i in atoms if not i&side)
    triples = [i|j|k for i,j,k in combinations(atoms,3)
               if not any((i|j|k)&~l==0 for l in lines)]
    planes.update(v for v in triples if not any(v&~p==0 for p in planes))
    assert all(sum(v&~p==0 for p in planes)==1 for v in triples)
    assert all(not(l&~p) or (l&p).bit_count()<=1 for l in lines for p in planes)
    assert all(p.bit_count()<=n-2 for p in planes)
    fulllines = set(lines)|{i|j for i,j in combinations(atoms,2)
                            if all((i|j)&~l for l in lines)}
    N = Counter((l.bit_count(),p.bit_count()) for p in planes for l in fulllines if not l&~p)

    # Work directly with mu, chi^rev, and the negative reduced-kernel inverse.
    # States are primal cyclic complements; their coordinates count labeled
    # points in interchangeable classes. No flag transform or DH*=V here.
    blocks = (*lines, A&~(lines[0]|lines[1]), B&~(lines[0]|lines[1]))
    size = tuple(m.bit_count() for m in blocks)
    allstates = list(product(*(range(k+1) for k in size)))
    def rep(s):
        return sum(sum([b for b in atoms if m&b][:k]) for m,k in zip(blocks,s))
    def rank(mask):
        if mask.bit_count()<=2:
            return mask.bit_count()
        if any(not mask&~l for l in fulllines):
            return 2
        if any(not mask&~p for p in planes):
            return 3
        return 4
    ranks = {s:rank(rep(s)) for s in allstates}
    states = sorted((s for s in allstates
                     if all(rank(rep(s)^b)==ranks[s] for b in atoms if rep(s)&b)),key=sum)
    null = {s:sum(s)-ranks[s] for s in states}
    zero = (0,)*len(size)
    H = {zero:(1,)}
    for s in states[1:]:
        mu = {s:1}
        h = [0]*null[s]
        for t in reversed(states):
            if t==s or any(b>a for a,b in zip(s,t)):
                continue
            u = null[s]-null[t]
            rev = [0]*(u+1)
            for w,m in mu.items():
                if m and all(a>=b for a,b in zip(w,t)):
                    copies = prod(comb(a-b,c-b) for a,b,c in zip(s,t,w))
                    rev[null[s]-null[w]] += m*copies
            mu[t] = -sum(rev)
            rev[u] += mu[t]
            assert sum(rev)==0
            twist = (-1)**u
            kernel = []
            value = 0
            for c in rev[:-1]:
                value -= twist*c
                kernel.append(value)
            assert kernel[-1]==twist*rev[-1]
            copies = prod(comb(a,b) for a,b in zip(s,t))
            for i,c in enumerate(kernel):
                for j,v in enumerate(H[t]):
                    h[i+j] += copies*c*v
        assert h==h[::-1] and min(h)>0
        H[s] = tuple(h)
    h = H[size]
    d = n-5
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    P = sp.Poly.from_list(h[::-1],x)
    G = sp.Poly.from_list(g[::-1],x)
    print(name,"side masks",A,B,"long line masks",lines,
          "line histogram",dict(Counter(l.bit_count() for l in fulllines)),
          "N",sorted(N.items()),"maximal primal flags",sum(l*k for (l,p),k in N.items()))
    print("dual flats",sum(prod(comb(a,b) for a,b in zip(size,s)) for s in states),
          "H ascending",h,"Gamma ascending",g)
    print("Gamma signs from 0 to -infinity",
          [sp.sign(G.eval(v)) for v in (0,*cuts)]+[(-1)**G.degree()*sp.sign(G.LC())],
          "Sturm (square-free degree, variations at -inf,0,+inf): Gamma",sturm(G),"H",sturm(P))

counts = Counter()
for n in range(14,31):
    for t in (0,1):
        for p in range(3,n-1):
            for q in range(3,min(p,n+t-p)+1):
                counts["size triples",t] += 1
                counts["cover triples",t] += (p+q==n+t)
                counts["shape signs",t] += (n-5)//2+1
print("scope",dict(counts))
```
