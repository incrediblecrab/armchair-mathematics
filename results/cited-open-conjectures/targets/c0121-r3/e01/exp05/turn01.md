```python
from math import comb
from random import Random
from itertools import product
from collections import defaultdict

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def coeff(a, b, k1, k2, k4, P, s, R):
    m = a-k1-k4
    if m < 0 or not 0 <= s <= b:
        return 0
    return C(a,k1)*C(a-k1,k4)*C(b,s)*sum(
        C(b-s,j)*C(m+s,k2-j)*C(a-k1,P+k1+k2-s-j)*C(a-k4,R+k4+m-k2+j)
        for j in range(max(0,k2-m-s), min(k2,b-s)+1)
    )

# At s=b only j=0 contributes. Enumerate exactly its positive endpoints;
# all other penultimate determinants are automatically nonnegative.
def check_boundary(a,b,k1,k4,k2,i,h):
    m = a-k1-k4
    P, R = b-k1-k2+i, -k4-m+k2+h
    L,T,U = (coeff(a,b,k1,k2,k4,P,s,R) for s in (b-2,b-1,b))
    assert U > 0
    if T*T < L*U:
        raise ValueError("boundary failure",a,b,k1,k2,m+b-k2,k4,P,R,(L,T,U))
    return int(L > 0)

nontrivial = endpoints = 0
for a,b in product(range(1,9),range(2,9)):
    for k1 in range(a+1):
        for k4 in range(a-k1+1):
            for k2,i,h in product(range(a-k1-k4+b+1),range(a-k1+1),range(a-k4+1)):
                nontrivial += check_boundary(a,b,k1,k4,k2,i,h)
                endpoints += 1
print("exhaustive boundary: endpoints, positive-neighbor determinants:", endpoints, nontrivial)

rng = Random(17035)
nontrivial = 0
for _ in range(20000):
    a,b = rng.randint(9,200),rng.randint(9,200)
    k1 = rng.randint(0,a)
    k4 = rng.randint(0,a-k1)
    nontrivial += check_boundary(a,b,k1,k4,rng.randint(0,a-k1-k4+b),
                                 rng.randint(0,a-k1),rng.randint(0,a-k4))
print("sampled large boundary: endpoints, positive-neighbor determinants:",20000,nontrivial)

# Independent sparse multiplication of the two cleared Ptolemy expansions.
# Exponent order: u1,u2,u3,u4,x,y,z.
def term(i,p,s,r):
    return tuple(int(t==i) for t in range(4))+(p,s,r)

A = ([term(0,-1,0,r) for r in (0,1)] + [term(3,p,0,-1) for p in (0,1)]
     + [term(1,p-1,-1,r) for p,r in product(range(2),repeat=2)]
     + [term(2,p,-1,r-1) for p,r in product(range(2),repeat=2)])
B = [term(1,0,0,0),term(2,0,0,0),term(1,0,-1,1),term(2,1,-1,0)]

def mul(f,terms):
    out = defaultdict(int)
    for e,c in f.items():
        for v in terms:
            out[tuple(i+j for i,j in zip(e,v))] += c
    return out

base = {(0,)*7:1}
counts = [0,0,0]
for a in range(1,6):
    base = mul(base,A)
    f = base
    for b in range(1,6):
        f = mul(f,B)
        for (k1,k2,k3,k4,P,Y,R),c in f.items():
            m = a-k1-k4
            assert k1+k2+k3+k4 == a+b and c == coeff(a,b,k1,k2,k4,P,-Y-m,R)
        for d in (4,5,6):
            lines = defaultdict(list)
            for e,c in f.items():
                lines[e[:d]+e[d+1:]].append((e[d],c))
            for fixed,line in lines.items():
                line.sort()
                if line[-1][0]-line[0][0]+1 != len(line):
                    raise ValueError("internal zero",a,b,d,fixed,line)
                for (_,L),(q,T),(_,U) in zip(line,line[1:],line[2:]):
                    if T*T < L*U:
                        raise ValueError("interior failure",a,b,d,fixed,q,(L,T,U))
                    counts[d-4] += 1
print("all 25 small products: positive triples checked in x,y,z:",counts)
print("a=b=4, cleared k=(1,3,3,1), P=R=0, s=0..4:",
      [coeff(4,4,1,3,1,0,s,0) for s in range(5)])
```
