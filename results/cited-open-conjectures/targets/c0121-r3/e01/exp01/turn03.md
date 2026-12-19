```python
from collections import defaultdict
from functools import cache
from itertools import product
from math import comb

# Sparse Laurent arithmetic; seed exponent order is (A,B,C,X,Y,Z).
one = {(0,)*6: 1}
def shift(f, axis, step):
    return {e[:axis] + (e[axis]+step,) + e[axis+1:]: c for e,c in f.items()}

def add(f, g):
    out = f.copy()
    for e,c in g.items():
        out[e] = out.get(e,0) + c
    return out

def mul(f, g):
    out = defaultdict(int)
    for e,c in f.items():
        for d,b in g.items():
            out[tuple(x+y for x,y in zip(e,d))] += c*b
    return dict(out)

# Ptolemy, then rotate the vertex labels by 3 and 6:
# X p13 = 1+A, B p04 = A p46+C, A p14 = 1+p04 p13.
ear = [shift(add(one,shift(one,d,1)),3+d,-1) for d in range(3)]
bridge = [shift(add(shift(ear[(d+1)%3],d,1),shift(one,(d+2)%3,1)),
                (d+1)%3,-1) for d in range(3)]
triangle = [shift(add(one,mul(bridge[d],ear[d])),d,-1) for d in range(3)]
arcs = triangle + ear[1:]  # 14,47,17,46,70

def power_product(factors, powers, identity):
    f = identity
    for g,p in zip(factors,powers):
        for _ in range(p):
            f = mul(f,g)
    return f

@cache
def D(r,s,t):
    factors = [{(0,0,0):1,(1,0,0):1,(1,1,0):1},
               {(0,0,0):1,(0,1,0):1,(0,1,1):1},
               {(0,0,0):1,(0,0,1):1,(1,0,1):1}]
    return power_product(factors,(r,s,t),{(0,0,0):1})

cases = terms = 0
for powers in product(range(6),repeat=5):
    if sum(powers)>5:
        continue
    r,s,t,b,c = powers
    direct = power_product(arcs,powers,one)
    predicted = {}
    for (i,j,k),d in D(r,s,t).items():
        for a1,a2,a3 in product(range(i+1),range(j+b+1),range(k+c+1)):
            e = (j-k-r+a1,k-i-s+a2,i-j-t+a3,-i,-j-b,-k-c)
            predicted[e] = d*comb(i,a1)*comb(j+b,a2)*comb(k+c,a3)
    assert direct == predicted, powers
    cases += 1
    terms += len(direct)
    if powers == (1,1,1,1,1):
        row = sorted((e[3],v) for e,v in direct.items()
                     if e[:3] == (-1,0,0) and e[4:] == (-2,-2))
        print("Ptolemy slice for r=s=t=j=k=h=L=1, (X exponent, coefficient):", row)
print("Whole Laurent expansions matched:",cases,"; nonzero coefficients matched:",terms)
```
