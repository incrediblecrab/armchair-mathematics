```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
import networkx as nx
import sympy as sp

q = sp.symbols("q")
Z, I, Q = (sp.Poly(v, q, domain=sp.ZZ) for v in (0, 1, q))

@cache
def gauss(n, k):
    if not 0 <= k <= n:
        return Z
    if k in (0, n):
        return I
    return gauss(n-1, k-1) + Q**k * gauss(n-1, k)

# Independent computation via Propositions 4.6 and 4.7.
# F[k] sums F*_[0,W](x) over rank-k flats W, coefficientwise in x.
def response(j):
    F = [[Z]*7 for _ in range(7)]
    F[0][0] = I if j == 0 else Z
    for k in range(1, 7):
        bottom = (-1)**(k+1) * gauss(6-j, k)
        F[k][:k+1] = [bottom]*(k+1)
        for i in range(1, k):
            step = (-1)**(k-i+1) * gauss(6-i, k-i)
            for d in range(i+1):
                v = F[i][d]*step
                for m in range(k-i+1):
                    F[k][d+m] += v
    H = [sum(((-1)**(6-k) * F[k][d-6+k] for k in range(6-d, 7)), Z)
         for d in range(7)]
    a = H[0]
    b = H[1]-5*a
    c = H[2]-10*a-3*b
    assert H == [a, 5*a+b, 10*a+3*b+c, 10*a+3*b+c, 5*a+b, a, Z]
    return a,b,c

cols = [response(j) for j in range(7)]
def gamma(w):
    return tuple(sum((u*v[k] for u,v in zip(w,cols) if u), Z) for k in range(3))
def coeff(p):
    return tuple(map(int,p.all_coeffs()))

atlas = nx.graph_atlas_g()
edges = list(combinations(range(7), 2))
edgebit = {e:1<<i for i,e in enumerate(edges)}
part = []
def visit(v, blocks, mask):
    if v == 7:
        part.append((mask,len(blocks)))
        return
    for block in blocks:
        extra = sum(edgebit[u,v] for u in block)
        block.append(v)
        visit(v+1,blocks,mask|extra)
        block.pop()
    visit(v+1,blocks+[[v]],mask)
visit(0,[],0)
fall = [Z,I]
for k in range(2,8):
    fall.append(fall[-1]*(Q-(k-1)))
classes = defaultdict(list)
for i,G in enumerate(atlas):
    if len(G) != 7 or not any(G.subgraph(B).number_of_edges() > len(B)
                              for B in nx.biconnected_components(G)):
        continue
    e = sum(edgebit[tuple(sorted(pair))] for pair in G.edges)
    ns = Counter(k for f,k in part if not (e & f))
    w = coeff(sum((n*fall[k] for k,n in ns.items()), Z))
    assert -w[1] == G.number_of_edges()
    classes[w].append(i)
assert (len(classes), sum(map(len,classes.values()))) == (282,911)

for p,n,expected in [
    (Q**3*(Q-1)*(Q-2)**2,7,(1710501235200,1767032455677,318968356972)),
    (Q**3*(Q-1)*(Q-2)*(Q-3),7,(1241492832000,1491915361695,300069503051)),
    (fall[7],23,(89513250165477837672,24734823214372724647,1289682727476683611))
]:
    assert tuple(int(s.eval(n)) for s in gamma(coeff(p))) == expected

root_patterns = Counter()
asymptotic = defaultdict(set)
data = {}
for w in classes:
    h = -w[1]
    a,b,c = gamma(w)
    U,V = 4*a*c,b*b
    D = V-U
    iv = D.intervals(eps=sp.Rational(1,100))
    assert all(hi <= h for (lo,hi),mult in iv)
    assert all(not (lo < 0 < hi) for (lo,hi),mult in iv)
    pattern = tuple(sum(mult for (lo,hi),mult in iv if pred(lo,hi))
                    for pred in (lambda l,u: u<=0 and l<0,
                                 lambda l,u: l==u==0,
                                 lambda l,u: l>=0 and u>0))
    root_patterns[pattern] += 1
    assert U.degree() == V.degree() == 28 and 4*U.LC() == 3*V.LC()
    correction = 4*U-3*V
    asymptotic[h].add((int(28-correction.degree()),
                       Fraction(int(correction.LC()),4*int(V.LC()))))
    data[w] = (U,V,coeff(U),coeff(V))
print("All-real discriminant root counts (negative,zero,positive), with multiplicity:",
      dict(sorted(root_patterns.items())))
print("R=4ac/b^2 tends to 3/4; first correction (power of 1/q, coefficient) by h:",
      {h:sorted(v) for h,v in sorted(asymptotic.items())})

def ev(cs,n):
    y = 0
    for u in cs:
        y = y*n+u
    return y
def fields_below(cut):
    out = set()
    for p in sp.primerange(2,cut):
        n = p
        while n < cut:
            out.add(n)
            n *= p
    return sorted(out)

# Prove the exact maximum over prime powers, not just over a grid.
for cut in (64,128,256,512):
    fields = fields_below(cut)
    best,winners,pairs = Fraction(0),[],0
    for w,(_,__,us,vs) in data.items():
        for n in fields:
            if n <= -w[1]:
                continue
            pairs += 1
            r = Fraction(ev(us,n),ev(vs,n))
            if r > best:
                best,winners = r,[(w,n)]
            elif r == best:
                winners.append((w,n))
    mins = [min(coeff((best.numerator*V-best.denominator*U).shift(cut)))
            for U,V,_,__ in data.values()]
    print("q cutoff, finite class/field pairs, strictly certified tails:",
          cut,pairs,sum(m>0 for m in mins))
    if min(mins)>0:
        print("Exact global maximum:",best,"minimum shifted tail coefficient:",min(mins))
        for w,n in winners:
            A,B,C = (int(s.eval(n)) for s in gamma(w))
            print("maximizer: w, q, atlas IDs, representative edges, gamma, discriminant:",
                  w,n,classes[w],sorted(atlas[classes[w][0]].edges()),
                  (A,B,C),B*B-4*A*C)
        break
else:
    print("Maximum not certified beyond final cutoff.")
```
