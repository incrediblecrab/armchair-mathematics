```python
from collections import defaultdict, Counter
from functools import cache

# Keys are exponents of p=x-1, y, z. Discard weight >16, not ordinary degree >16.
O = (0, 0, 0)
P, Y, Z = (1, 0, 0), (0, 1, 0), (0, 0, 1)
def addprod(out, f, g):
    for (a,b,c), v in f.items():
        for (h,i,j), w in g.items():
            A,B,C = a+h,b+i,c+j
            if 2*A+B+C <= 16:
                out[A,B,C] += v*w

# Single maximal-label insertion: U=x+uVW, V=y+uUW, W=z+uUV.
F = [[{O:1, P:1}], [{Y:1}], [{Z:1}]]
for r in range(1,6):
    for h,(i,j) in enumerate(((1,2),(0,2),(0,1))):
        out = defaultdict(int)
        for s in range(r):
            addprod(out, F[i][s], F[j][r-1-s])
        F[h].append(dict(out))
F[0][0] = {P:1}  # p maps to U-1

@cache
def mon(a,b,c,r):
    if r == 0:
        return {(a,b,c):1}
    if not (a or b or c):
        return {}
    h = 0 if a else 1 if b else 2
    ex = [a,b,c]
    ex[h] -= 1
    out = defaultdict(int)
    for s in range(r+1):
        addprod(out, F[h][s], mon(*ex,r-s))
    return dict(out)

# Orbit basis: distinct monomials in an orbit are added, diagonal not doubled.
states = [(a,b,c) for a in range(9) for b in range(17-2*a)
          for c in range(b,17-2*a-b,2)]
even = [s for s in states if s[1]%2 == 0]
assert (0,0,2) in even and len(even) == len(set(even))
@cache
def block(s,r):
    a,b,c = s
    out = Counter()
    for B,C in ([(b,c)] if b == c else [(b,c),(c,b)]):
        for (h,i,j), v in mon(a,B,C,r).items():
            assert i%2 == j%2 == (b+r)%2
            if i <= j:
                out[h,i,j] += v
    return dict(out)

def forward(v,word):
    for r in word:
        out = Counter()
        for s,val in v.items():
            for d,m in block(s,r).items():
                out[d] += val*m
        v = out
    return v

# Example 1.9, lifted to raw exponents and translated by x=1+p.
sample = forward({O:1,P:1},(2,2))
assert {s:v for s,v in sample.items() if s[0]==0} == {
    (0,0,2):3, (0,0,4):1, (0,2,2):10}

ix = {s:j for j,s in enumerate(even)}
motifs = {"A":(2,5,1), "B":(1,5,2)}
matrix = {h:[[(ix[d],m) for d,m in forward({s:1},word).items()]
             for s in even] for h,word in motifs.items()}

# Back-propagate five signed evaluation functionals; denominator scales are q^8.
pts = [(-1,1,1),(-1,2,-1),(-1,6,1),(-1,32,-1),(0,1,1)]
def terminal(s,n,q,sgn):
    a,b,c = s
    if a or b+c != 16:
        return 0
    return sgn*sum(n**j*q**(8-j) for j in sorted({b//2,c//2}))
def pull(M,cols):
    return [[sum(m*v[j] for j,m in row) for row in M] for v in cols]

level = {"":[[terminal(s,*pt) for s in even] for pt in pts]}
strict = ix[0,0,2]
first_pass = None
print("orbit states:", len(even), "even,",len(states)-len(even),"odd",flush=True)
for ell in range(1,9):
    level = {h+w:pull(M,v) for w,v in level.items() for h,M in matrix.items()}
    neg = [0]*5
    zero = [0]*5
    passed = 0
    witness = None
    strict_min = [min(v[j][strict] for v in level.values()) for j in range(5)]
    for w,cols in level.items():
        ok = True
        for j,col in enumerate(cols):
            neg[j] += sum(x<0 for x in col)
            zero[j] += col.count(0)
            for s,x in enumerate(col):
                if x < 0 or (s == strict and x == 0):
                    ok = False
                    if witness is None:
                        witness = (w, even[s], pts[j][:2], x)
        passed += ok
    print("ell",ell,"passing words",passed,"/",len(level),
          "wrong signs",neg,"zeros",zero,"first failure",witness,flush=True)
    if first_pass is None and passed == len(level):
        first_pass = ell
        print("first uniform pass: signed, scaled minima on y^2+z^2:",strict_min,flush=True)
print("shortest uniform certificate:",first_pass,flush=True)
```
