```python
from math import comb
from functools import cache

@cache
def ci(n, q):
    a = [1]
    for d in [2]*q + [3]*(n-q):
        a = [sum(a[i-j] for j in range(d) if 0 <= i-j < len(a))
             for i in range(len(a)+d-1)]
    return tuple(a)

@cache
def mac(h, i):
    v = 0
    for j in range(i, 0, -1):
        if h == 0:
            break
        k = j
        while comb(k+1,j) <= h:
            k += 1
        h -= comb(k,j)
        v += comb(k+1,j+1)
    return v

def grows(i, a, b, n):
    if i == 0:
        return b <= n*a
    return b <= mac(a,i) - int(i >= 2 and a > 0)

def fits(U, row):
    t = len(U)-1
    if any(not 0 <= a <= U[i] for i,a in enumerate(row)):
        return False
    return all(grows(i,a,b,U[1]) and
               grows(t-i-1,U[i+1]-b,U[i]-a,U[1])
               for i,(a,b) in enumerate(zip(row,row[1:])))

# Independently recover the admissible s without assuming the previous s-table.
# D=(R/((T):L)); its quadratic ideal has dimension s and height q.
def d3_values(s):
    out = set()
    for q in ([0] if s == 0 else range(1,min(5,s)+1)):
        U = ci(5,q)
        cap = min(23,U[3])
        if q == 1 and s > 1:
            if s > 5:
                continue
            # Common factor times s linears, plus four independent restrictions
            # to the common factor hyperplane.
            cap = min(cap, 35-5*s+comb(s,2)-4)
        if q < s:
            # One extra quadric f in the mixed CI generates a copy, shifted
            # by two, of G=U/Ann(f) of socle degree 8-q. If G has k variables,
            # at least max(0,q-(5-k)) regular quadrics survive in a mixed CI.
            min_k = min(k for k in range(6)
                        if 2*k-max(0,q-(5-k)) >= 8-q)
            cap = min(cap, U[3]-min_k)
        out.update(d for d in range(cap+1) if fits(U,(1,5,15-s,d)))
    return sorted(out)

print("s | max D3 | max C4 | implied min p | pairs at p=10,11")
for s in range(9):  # dim Tbar=12-s >= 4
    ds = d3_values(s)
    cs = [c for c in range(20) if fits(ci(4,0),(1,4,10,8+s,c))]
    pairs = {p: [(d,c) for d in ds for c in cs if d+c == 45-p]
             for p in (10,11)}
    print(s, max(ds), max(cs), 45-max(ds)-max(cs), pairs)

# A check using only ONE socle quadric, independent of the height of all e
# restricted quadrics or any extension of the displayed flag.
U = ci(4,1)
print("mixed CI (2,3,3,3):", U)
for s in (1,2):
    cs = [c for c in range(U[4]+1) if fits(U,(1,4,9,8+s,c))]
    print("e>=1: s, max C4, implied min p:",s,max(cs),45-max(d3_values(s))-max(cs))

# Independent direct count of the quartic upper bounds used for the char-2
# moving-double-factor case: the first polynomial counts squarefree monomials,
# the second counts ternary monomials with exponents below three.
from itertools import product
r = sum(sum(a)==3 for a in product(range(2),repeat=4))
t = sum(sum(a)==4 for a in product(range(3),repeat=3))
print("char 2: colon_3 + section_4 <=",r,"+",t,"=",r+t)
```
