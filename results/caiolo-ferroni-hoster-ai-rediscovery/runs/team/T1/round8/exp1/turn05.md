```python
from fractions import Fraction
from itertools import product
from math import factorial, comb

M = 100
shapes = [(3,3), (3,5), (5,5)]
bits = (16*factorial(M+8)).bit_length()
mask = (1 << bits)-1

# Count stable-descent permutations ending in a descent, weighted by the
# last within-block ranks in A and B. Prefix sums implement rank insertion.
def family(a,b):
    A,B = a-1,b-1
    empty = ((),(),0,0)
    old, rows = {}, {}
    for k in range(M+1):
        now = {}
        for i,j in product(range(A+1),range(B+1)):
            v = (i,j,k)
            groups = []
            for h,q in enumerate(v):
                if not q:
                    groups.append(empty)
                    continue
                prev = (now[i-1,j] if h==0 else now[i,j-1] if h==1 else old[i,j])
                up = int(sum(v)==1) + sum(U+D for _,_,U,D in prev[:h])
                down = sum(s[2] for s in prev[h:])
                pu,pd = prev[h][:2]
                u,d = [],[]
                weighted = (h==0 and i==A) or (h==1 and j==B)
                for z in range(q):
                    w = z+1 if weighted else 1
                    u.append(w*up)
                    d.append((w*down)<<bits)
                    if z+1<q:
                        up += pu[z]+pd[z]
                        down -= pu[z]
                groups.append((u,d,sum(u),sum(d)))
            now[i,j] = groups
        if k>=4:
            total = sum(s[3] for s in now[A,B])
            assert total & mask == 0
            total >>= bits
            g = []
            for _ in range((A+B+k-2)//2+1):
                g.append(total & mask)
                total >>= bits
            assert not total and min(g)>0 and 2*g[0]==A*B*(2*k+A+B)
            rows[k,a,b] = g
        old = now
    return rows

rows = {}
for a,b in shapes:
    rows.update(family(a,b))
for v,ref in [((4,3,3),[24,1903,9571,3026]),
              ((4,3,5),[56,19314,364506,908803,182516]),
              ((4,5,5),[128,178764,9628295,79223335,117508203,16262810])]:
    assert rows[v] == ref
print("exact gamma polynomials",len(rows),"through m =",M,flush=True)

def sgn(g,q):
    p,h = q.numerator,q.denominator.bit_length()-1
    assert q.denominator == 1<<h
    z = g[-1]
    for j,c in enumerate(reversed(g[:-1]),1):
        z = (c<<(h*j))-p*z
    return (z>0)-(z<0)

def mesh_brackets(E,r):
    for L in (8,16,32,64):
        pairs = []
        last, side, zero = Fraction(0),1,None
        for e in range(-r-3,15):
            base = Fraction(2)**e/L
            for z in range(L,2*L):
                q = base*z
                s = sgn(E,q)
                if not s:
                    zero = q
                    continue
                if s!=side:
                    pairs.append((zero,zero) if zero is not None else (last,q))
                last,side,zero = q,s,None
        if len(pairs)==len(E)-1:
            return pairs
    raise ArithmeticError(("Eulerian reference mesh too coarse",r))

def floorcut(q,L):
    if not q:
        return q
    e = q.numerator.bit_length()-q.denominator.bit_length()
    if Fraction(2)**e > q:
        e -= 1
    step = Fraction(2)**e/L
    return (q//step)*step

levels = (1,2,4,8,16,32,64,128)
passes = {L:0 for L in levels}
exceptions = set()
inequalities = 0
E = [1]
for r in range(2,M+8):
    E = [((j+1)*E[j] if j<len(E) else 0)+(2*(r-2*j)*E[j-1] if j else 0)
         for j in range((r-1)//2+1)]
    this = {v:g for v,g in rows.items() if sum(v)-3 == r}
    if not this:
        continue
    grid_ok = {L:set(this) for L in levels}
    for i,(lo,hi) in enumerate(mesh_brackets(E,r)):
        expected = (-1)**i
        for _ in range(100):
            bad = [v for v,g in this.items() if sgn(g,lo)!=expected or sgn(g,hi)!=expected]
            if (not bad and floorcut(lo,128)==floorcut(hi,128)) or lo==hi:
                break
            mid = (lo+hi)/2
            s = sgn(E,mid)
            if s==0:
                lo=hi=mid
            elif s==expected:
                lo=mid
            else:
                hi=mid
        else:
            bad = [v for v,g in this.items() if sgn(g,lo)!=expected or sgn(g,hi)!=expected]
        assert floorcut(lo,128)==floorcut(hi,128)
        exceptions.update(bad)
        if i:
            inequalities += len(this)
            for L in levels:
                q = floorcut(lo,L)
                grid_ok[L] = {v for v in grid_ok[L] if sgn(this[v],q)==expected}
    for L in levels:
        passes[L] += len(grid_ok[L])
print("exact strict Eulerian interlacings",len(rows)-len(exceptions),"/",len(rows),
      "exceptions",sorted(exceptions),flush=True)
print("rank-only rounded cut successes (subdivisions/octave : complete cases)",passes)
print("internal cut tests per complete sweep",inequalities)

for v in sorted(exceptions):
    import sympy as sp
    t = sp.symbols("t")
    g = rows[v]
    P = sp.Poly.from_list(g[::-1],t,domain="ZZ")
    Q = P.sqf_part()
    roots = Q.intervals(inf=-sp.oo,sup=0,fast=True)
    if len(roots) != Q.degree():
        h = sum(v)-4
        H = [sum(c*comb(h-2*j,s-j) for j,c in enumerate(g) if 0<=s-j<=h-2*j)
             for s in range(h+1)]
        print("DEFICIT (m,a,b)",v,"H ascending",H,"G ascending",g,
              "sqf degree",Q.degree(),"negative roots",len(roots),flush=True)
        break
```
