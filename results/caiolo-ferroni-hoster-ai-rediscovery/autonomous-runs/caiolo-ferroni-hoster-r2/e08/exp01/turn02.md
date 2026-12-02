```python
from pathlib import Path
import sys
work = Path("/home/runner/work/_temp/w/plane_chow_ipr6t_fz")
sys.path.insert(0, str(work))
from plane import *
from math import lcm
from collections import Counter

# Independent check on a nonsubspace K: enumerate actual binary spans and use
# chi = mu*zeta^rev, reverse, sign-twist, divide by x-1, and invert.
def direct_binary(d, b, K):
    atoms = set(K)
    offset = d
    for n in b:
        atoms.update((v << offset) | w
                     for v in range(1, 1 << n) for w in range(1 << d))
        offset += n
    spans = {frozenset({0})}
    for v in sorted(atoms):
        spans.update([S.union(u ^ v for u in S) for S in spans if v not in S])
    flats = sorted(sum(1 << u for u in S) for S in spans)
    dim = [s.bit_count().bit_length()-1 for s in flats]
    below, above = [0]*len(flats), [0]*len(flats)
    for t,T in enumerate(flats):
        for s in range(t):
            if flats[s] & T == flats[s]:
                below[t] |= 1 << s
                above[s] |= 1 << t
    def bits(S):
        while S:
            bit = S & -S
            yield bit.bit_length()-1
            S -= bit
    H = [[0]*max(1,e) for e in dim]
    H[0][0] = 1
    for s in range(len(flats)):
        mu = {s:1}
        for t in bits(above[s]):
            e = dim[t]-dim[s]
            numer = [0]*(e+1)
            for u in bits(below[t] & (above[s] | (1 << s))):
                numer[dim[u]-dim[s]] += mu[u]
            mu[t] = numer[e] = -sum(numer)
            c = 0
            for j in range(e):
                c -= (-1)**e * numer[j]
                for i,z in enumerate(H[s]):
                    H[t][i+j] += c*z
            assert c == (-1)**e*mu[t]
    return len(flats), tuple(H[-1])

def expand_gamma(g, n):
    h = [0]*(n+1)
    for j,c in enumerate(g):
        for k in range(n-2*j+1):
            h[j+k] += c*comb(n-2*j,k)
    return tuple(h)

K = {1,2,3,4,5}
lines = {frozenset((a,b,a^b)) for a,b in combinations(range(1,8),2)}
sizes = [len(K & ell) for ell in lines if len(K & ell)>=2]
rows,_ = affine(2,3,(1,2))
gam = specialize(rows,len(K),len(sizes),sum(sizes))
nf,H = direct_binary(3,(1,2),K)
assert H == expand_gamma(gam,5)
print("Direct inversion: q=2,d=3,b=(1,2),K=",sorted(K),
      "(p,L,I)=", (len(K),len(sizes),sum(sizes)),
      "flats=",nf,"Gamma=",gam,"H*=",H,flush=True)

# Exact bounding boxes accelerate repeated linear minimizations. All vertex
# coordinates have one common positive denominator; no floating-point LP.
@cache
def support(q):
    V = vertices(q)
    S = lcm(*(v[3] for v in V))
    pts = []
    for p,L,I,k in V:
        P,U,J = S*p,(S//k)*L,(S//k)*I
        pts.append((P,U,J,J-2*U,(p,L,I,k)))
    def build(seq):
        if len(seq)<=8:
            box = tuple((min(w[i] for w in seq),max(w[i] for w in seq))
                        for i in range(4))
            return box,seq,None
        m=len(seq)//2
        left,right=build(seq[:m]),build(seq[m:])
        box=tuple((min(x[0],y[0]),max(x[1],y[1]))
                  for x,y in zip(left[0],right[0]))
        return box,left,right
    return S,build(pts)

def minimum(q,row):
    S,tree=support(q)
    a,b,c,d=row
    best=who=None
    def visit(node):
        nonlocal best,who
        box,left,right=node
        def lb(coef,i):
            return coef*box[i][coef<0]
        if best is not None and (a*S+lb(b,0)+max(lb(c,1)+lb(d,2),
                                    lb(c+2*d,1)+lb(d,3)))>=best:
            return
        if right is None:
            for P,U,J,_,w in left:
                z=a*S+b*P+c*U+d*J
                if best is None or z<best:
                    best,who=z,w
        else:
            visit(left)
            visit(right)
    visit(tree)
    return Fraction(best,S),who

for q in (2,3,4,5,7,8,9,11,13,16):
    counts=Counter()
    worst=first=None
    N=q*q+q+1
    for r in range(9,22):
        for d in range(3,min(7,r-2)+1):
            for b in tuples(r,d):
                rows,empty=affine(q,d,b)
                full=specialize(rows,N,N,(q+1)*N)
                try:
                    sep=separators(empty,full)
                except ArithmeticError:
                    counts["endpoint-grid failures"]+=1
                    if first is None: first=("endpoints",r,d,b,empty,full)
                    continue
                evals=[tuple(v[0] for v in rows)]
                evals.extend(tuple((-1)**j*ev(v,t.numerator,t.denominator)
                                   for v in rows) for j,t in enumerate(sep,1))
                evals.append(tuple(v[-1] for v in rows))
                mins=[minimum(q,row) for row in evals]
                if not counts["tuples"]:
                    assert [z for z,_ in mins]==[min_eval(row,vertices(q))[0]
                                                   for row in evals]
                counts["tuples"]+=1
                counts["minimizations"]+=len(mins)
                for z,w in mins:
                    counts["min at p=3" if w[0]==3 else
                           "min at p=N" if w[0]==N else "interior min"]+=1
                val=min(z for z,_ in mins)
                if worst is None or val<worst: worst=val
                if val<=0:
                    counts["failed tuples"]+=1
                    if first is None: first=("margin",r,d,b,sep,mins)
                if (r,d,b)==(9,3,(1,2,3)):
                    print("rank-nine reference; q, |separators|, minimizing p:",
                          q,sep,[w[0] for _,w in mins],flush=True)
    print("q, projected vertices, counts, smallest cleared margin, first failure:",
          q,len(vertices(q)),dict(counts),worst,first,flush=True)
```
