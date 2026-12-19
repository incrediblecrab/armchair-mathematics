```python
from math import comb
from itertools import product

# Each fixed count is stored as its value at s=1 and its increment per unit of s.
# Four trace types suffice: identity, nonidentity center, D-line, other line.
def slice_counts(m, v):  # v = 2u
    lo = -m - v // 2
    hi = 2*m - (v + 1) // 2
    R = [0, 0, 0]
    for a in range(-m, m + 1):
        left = max(-m, lo-a, (a-hi+1)//2, lo+2*a)
        right = min(m, hi-a, (a-lo)//2, hi+2*a)
        if left <= right:
            for j in range(3):
                R[j] += (right+a-j)//3 - (left-1+a-j)//3
    return (sum(x**3 for x in R) + 6*R[0]*R[1]*R[2], 1, R[0], sum(R))

# Independently check the slice formula by enumerating actual fixed triples.
def rot(p, n):
    a, b = p
    return ((a, b), (-b, a-b), (b-a, -a))[n % 3]

for m in range(3):
    for v in range(2*m + 1):
        plane = [(a,b) for a,b in product(range(-m,m+1), repeat=2)
                 if all(-2*m-v <= 2*L <= 4*m-v
                        for L in (a+b, a-2*b, b-2*a))]
        pts = [(x,y,z) for x,y,z in product(plane, repeat=3)
               if (sum(x)+sum(y)+sum(z)) % 3 == 0]
        ident, center, diag, shift = slice_counts(m,v)
        for i,j,c in product(range(3), repeat=3):
            # S^i D^j Z^c; coordinate indices are taken modulo 3.
            actual = sum(all(p[(h+i)%3] == rot(p[h], c+j*h) for h in range(3))
                         for p in pts)
            expected = shift if i else diag if j else center if c else ident
            assert actual == expected, (m,v,i,j,c,actual,expected)

def mul(p, r):
    out = [0]*(len(p)+len(r)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(r):
            out[i+j] += x*y
    return out

def detpoly(fixed, conjugate_pairs):
    p = [(-1)**i * comb(fixed,i) for i in range(fixed+1)]
    for _ in range(conjugate_pairs):
        p = mul(p, (1,1,1))
    return p

det = [detpoly(8,0), detpoly(2,3), detpoly(4,2), detpoly(4,2)]
F = []
for m in range(73):
    slices = [slice_counts(m,v) for v in range(2*m+1)]
    F.append(tuple(tuple(map(sum, zip(*slices[p::2]))) if slices[p::2] else (0,)*4
                   for p in range(2)))

def traces(N,k,p):
    return tuple(sum(w*F[k-N*i][p][g] for i,w in enumerate(d) if N*i <= k)
                 for g,d in enumerate(det))

# Multiplicities per irrep; the four types have 1,2,6,2 irreps respectively.
names = ("trivial", "kernel-D", "kernel-other", "nonlinear")
weights = (1,2,6,2)
def mult(t):
    a,z,d,b = t
    B = d+3*b
    nums = (a+2*z+6*B, a+2*z-3*B+9*d, a+2*z-3*B+9*b, 3*(a-z))
    assert all(x % 27 == 0 for x in nums), (t,nums)
    x = tuple(n//27 for n in nums)
    assert x[0]+2*x[1]+6*x[2]+6*x[3] == a
    return x

for N in (3,9):
    # Polynomiality and Prop. 2.28 bound all q-degrees by 8*N-1.
    rows = [(mult(traces(N,k,0)), mult(traces(N,k,1))) for k in range(8*N)]
    assert traces(N,8*N,0) == traces(N,8*N,1) == (0,)*4
    print("\nN =",N,"; multiplicity = base + (s-1)*slope")
    for p,label in enumerate(("base","slope")):
        print(label, "negative and zero counts (counting individual irreps):",
              [sum(weights[j] for row in rows for j,x in enumerate(row[p])
                   if (x < 0 if neg else x == 0)) for neg in (True,False)])
        print(label, "minimum on degrees N+1 through 8N-N-1:",
              min((x,k,names[j]) for k,row in enumerate(rows)
                  if N < k < 7*N for j,x in enumerate(row[p])))
        print(label, "zeros by type:",
              {name:[k for k,row in enumerate(rows) if row[p][j]==0]
               for j,name in enumerate(names)})
    if N == 3:
        print("q^4 traces (identity, center, D, S=SD=SD^2):",
              "base",traces(3,4,0),"slope",traces(3,4,1))
        print("q^4 multiplicities:",rows[4])
        print("k : least base, least slope (minimized independently)")
        for k,(base,slope) in enumerate(rows):
            print(k,min(base),min(slope))
    print("first negative, if any:",
          next(((k,names[j],base[j],slope[j]) for k,(base,slope) in enumerate(rows)
                for j in range(4) if min(base[j],slope[j])<0), None))
```
