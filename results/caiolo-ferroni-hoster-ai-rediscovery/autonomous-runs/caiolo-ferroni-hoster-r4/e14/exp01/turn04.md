```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb, factorial
from time import monotonic

# High-rank stress test within the same hypothesis: K_{1,n}, with
# arbitrary marks on the center and leaves, and symbolic q >= 2.
start = monotonic()
R = 128
bits = (factorial(R+1) << (R+5)).bit_length()
B = 1 << bits

# For permutations by first letter, count stable descent sets, with
# or without a descent at the first position; optionally forbid a
# descent at the last position. Polynomial variable is packed at B.
def refinements(forbid_last):
    old, no = [1], [1]
    total, first_forbidden = [1,1], [1,1]
    for m in range(2,R+1):
        a,b = sum(old),0
        row,nr = [],[]
        for l in range(m):
            nr.append(a)
            row.append(a if forbid_last and m==2 else a+B*b)
            if l<m-1:
                a -= old[l]
                b += no[l]
        old,no = row,nr
        total.append(sum(old))
        first_forbidden.append(sum(no))
    return total,first_forbidden

P,_ = refinements(False)
E,L = refinements(True)

# With center marked, label its axis first and order other columns by
# leaf. Each maximal chain resolves the n leaves and the center in a
# permutation order. A leaf resolved before the center gives b_i=q+u_i
# choices of label, a leaf after the center just one. All comparisons
# of labels are therefore comparisons of the permutation letters.
# Splitting the stable-ASCENT formula at its minimum gives
# prod(b_i)*P_n + t*sum_{k=0}^{n-2} e_k(b)*P_k*L_{n-k}.
# Indeed, the first step to the right of the minimum is an ascent,
# so the suffix must forbid ascents at both ends; a one-letter suffix
# is impossible. Complementing the letters counts ascents by descents.
# Deleting the center axis subtracts (1+x)A_n: every nonempty flat
# avoiding that axis acquires at least two columns upon adjoining it
# and taking closure (q>=2). Theorem 6.6 thus has no proper-flat terms.
def unpack(z,d):
    assert z>=0
    row = []
    for _ in range(d+1):
        row.append(z & (B-1))
        z >>= bits
    assert z==0
    return tuple(row)

@cache
def basis(n):
    w = [B*P[k]*L[n-k] for k in range(n-1)]
    assert P[n]+sum(comb(n,k)*v for k,v in enumerate(w))==E[n+1]
    # Coefficient of e_j(b_1-2,...,b_n-2).
    rows = [(P[n] << (n-j)) +
            sum((comb(n-j,k-j) << (k-j))*w[k] for k in range(j,n-1))
            for j in range(n+1)]
    return tuple(unpack(g,n//2) for g in rows+[rows[0]-E[n]])

def actual(n,u,c,q):
    es = [1]
    for i in range(n):
        v = q-2+(i<u)
        es = [a+b*v for a,b in zip(es+[0],[0]+es)]
    rows = basis(n)
    return tuple((rows[0] if c else rows[-1])[i] +
                 sum(es[j]*rows[j][i] for j in range(1,n+1))
                 for i in range(n//2+1))

# Independent defining inversion. C is zeta aggregated by upper
# interval type; M=C^{-1} is the aggregated Mobius function.
# Use B_m=(m,-1,-1) and star=(marked leaves,unmarked leaves,center mark).
def boolean(m):
    return m,-1,-1

def rank(s):
    u,v,c = s
    return u if c==-1 else u+v+1

@cache
def incidence(s,q):
    u,v,c = s
    if c==-1:
        return {boolean(k):comb(u,k) for k in range(u+1)}
    n = u+v
    C = Counter({s:1})
    for a in range(u+1):
        for b in range(v+1):
            if a+b==0:
                continue
            t = (u-a,v-b,1) if a+b<n else boolean(1)
            C[t] += comb(u,a)*comb(v,b)*(q+1)**a*q**b
    for z in range(0 if c else 1,n+1):
        C[boolean(n-z)] += comb(n,z)
    return C

@cache
def defining(s,q,x):
    if not rank(s):
        return 1
    C = incidence(s,q)
    M = {s:1}
    h = 0
    for t in sorted((t for t in C if t!=s),key=rank,reverse=True):
        j = rank(s)-rank(t)
        prior = [(rank(s)-rank(v),m*incidence(v,q).get(t,0)) for v,m in M.items()]
        mu = -sum(a for k,a in prior)
        M[t] = mu
        num = (-1)**j*(mu*x**j+sum(a*x**k for k,a in prior))
        K,rem = divmod(num,x-1)
        assert not rem
        h += K*defining(t,q,x)
    return h

def chow(n,g):
    return tuple(sum(a*comb(n-2*j,i-j) for j,a in enumerate(g) if j<=i<=n-j)
                 for i in range(n+1))

from sympy import Poly, symbols
X = symbols('x')
for q in (2,3,4,8):
    for u in (0,3,8):
        for c in (0,1):
            n = 8
            g = actual(n,u,c,q)
            h = chow(n,g)
            for x in (0,*range(2,n+2)):
                assert defining((u,n-u,c),q,x)==sum(a*x**i for i,a in enumerate(h))
            if (q,u,c)==(3,3,0):
                pol = Poly.from_list(list(reversed(h)),X)
                seq = pol.sqf_part().sturm()
                def var(signs):
                    signs = [z>0 for z in signs if z]
                    return sum(a!=b for a,b in zip(signs,signs[1:]))
                print("defining-inversion example: 8 leaves, 3 marked, center unmarked, q=3",
                      "gamma",g,"H ascending",h,"squarefree degree and Chow Sturm variations",
                      (seq[0].degree(),var([s.LC()*(-1)**s.degree() for s in seq]),
                       var([s.eval(0) for s in seq])),flush=True)
print("24 rank-nine star polynomials checked by defining inversion at 9 points each",flush=True)

# Choose common alternating rational sign nodes for ALL coefficient
# rows, including the modified constant row for center absent.
def ev(g,f):
    a = -f.numerator
    e = f.denominator.bit_length()-1
    assert 1<<e == f.denominator
    z,h = g[-1],0
    for v in reversed(g[:-1]):
        h += e
        z = z*a+(v<<h)
    return z

def cert(r):
    n = r-1
    d = n//2
    rows = basis(n)
    ends = min(g[0] for g in rows),min(g[-1] for g in rows)
    assert min(ends)>0
    ref = rows[n]
    for scale in (16,32,64):
        runs = []
        for e in range(-n-6,2*n.bit_length()+3):
            for m in range(scale,2*scale):
                f = Fraction(m<<max(0,e),scale<<max(0,-e))
                v = ev(ref,f)
                if v:
                    s = 1 if v>0 else -1
                    if not runs or runs[-1][0]!=s:
                        runs.append((s,[]))
                    runs[-1][1].append(f)
        if len(runs)!=d+1:
            continue
        nodes = []
        for i in range(1,d):
            sign,band = runs[i]
            assert sign==(-1)**i
            while band:
                f = band[len(band)//2]
                for g in rows:
                    if sign*ev(g,f)<=0:
                        band = [a for a in band if sign*ev(g,a)>0]
                        break
                else:
                    nodes.append(f)
                    break
            if not band:
                break
        if len(nodes)==d-1:
            return ends,nodes
    return ends,None

passed = set()
ranks = list(dict.fromkeys([9,32,64,96,128]+list(range(10,R+1))))
for r in ranks:
    if monotonic()-start>235:
        break
    ends,nodes = cert(r)
    if nodes is None:
        print("common coefficient nodes not established at rank",r,
              "(not evidence of a Sturm deficit)",flush=True)
        continue
    passed.add(r)
    if r in (9,32,64,96,128):
        print("rank",r,"coefficient polynomials",r+1,"strict endpoint minima",ends,
              "internal nodes",len(nodes),"nearest/farthest",str(-nodes[0]),str(-nodes[-1]),
              "seconds",round(monotonic()-start,1),flush=True)
print("all-q star certificates: ranks",sorted(passed),"time",round(monotonic()-start,1))
```
