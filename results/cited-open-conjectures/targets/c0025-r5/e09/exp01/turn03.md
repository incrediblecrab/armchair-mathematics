```python
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt, lcm
from random import Random
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

# Columns: cycle shape, ordinary centralizer, number of ordinary classes
# in the rational class. These are the exact class censuses from turn 2.
data = {
23: """
1^23 10200960 1
1^7.2^8 2688 1
1^5.3^6 180 1
1^3.2^2.4^4 32 1
1^3.5^4 15 1
1.2^2.3^2.6^2 12 1
1^2.7^3 14 2
1.2.4.8^2 8 1
1.11^2 11 2
2.7.14 14 2
3.5.15 15 2
23 23 2
""",
24: """
1^24 244823040 1
1^8.2^8 21504 1
2^12 7680 1
1^6.3^6 1080 1
3^8 504 1
1^4.2^2.4^4 128 1
2^4.4^4 384 1
4^6 96 1
1^4.5^4 60 1
1^2.2^2.3^2.6^2 24 1
6^4 24 1
1^3.7^3 42 2
1^2.2.4.8^2 16 1
2^2.10^2 20 1
1^2.11^2 11 1
2.4.6.12 12 1
12^2 12 1
1.2.7.14 14 2
1.3.5.15 15 2
3.21 21 2
1.23 23 2
"""
}

def shape_string(s):
    out = []
    for t in s.split("."):
        a, *b = map(int,t.split("^"))
        out.extend([a]*(b[0] if b else 1))
    return tuple(sorted(out))

def shape(p,n):
    seen = set()
    cy = []
    for i in range(n):
        if i not in seen:
            k = 0
            while i not in seen:
                seen.add(i)
                i = p[i]
                k += 1
            cy.append(k)
    return tuple(sorted(cy))

def table(p):
    return p.ljust(256,b"\0")

a = bytes(list(range(1,23))+[0,23])
b = bytearray(range(24))
for cyc in [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]:
    for i,j in zip(cyc,cyc[1:]+cyc[:1]):
        b[i-1] = j-1
b = bytes(b)
c = bytes([23]+[(-pow(x,-1,23))%23 for x in range(1,23)]+[0])
one = bytes(range(24))

def image(x,p):
    y = 0
    while x:
        bit = x & -x
        y |= 1 << p[bit.bit_length()-1]
        x ^= bit
    return y

for exps in [(11,9,7,6,5,1,0),(11,10,6,5,4,2,0)]:
    poly = sum(1<<j for j in exps)
    code = [0]
    for j in range(12):
        code += [x^(poly<<j) for x in code]
    code = {x | ((x.bit_count()%2)<<23) for x in code}
    if all(image(x,g) in code for g in (a,b,c) for x in code):
        break
else:
    raise ArithmeticError("No invariant extended Golay code")
assert len(code)==4096 and sum(x.bit_count()==8 for x in code)==759
print("Golay polynomial exponents:",exps,flush=True)

def fixed(X,p):
    return sum(image(x,p)==x for x in X)

def subset_fix(cy,k):
    coef = [1]+[0]*k
    for d in cy:
        for i in range(k,d-1,-1):
            coef[i] += coef[i-d]
    return coef[k]

def compute(n):
    rec = [line.split() for line in data[n].splitlines() if line.strip()]
    names = [s for s,z,t in rec]
    shapes = [shape_string(s) for s in names]
    Z = [int(z) for s,z,t in rec]
    num = [int(t) for s,z,t in rec]
    N = Z[0]
    mass = [t*(N//z) for t,z in zip(num,Z)]
    assert sum(mass)==N and all(sum(k)==n for k in shapes)
    orders = [lcm(*k) for k in shapes]
    C = len(rec)
    where = {k:i for i,k in enumerate(shapes)}
    pmap = []
    for k,m in zip(shapes,orders):
        pmap.append([where[tuple(sorted(t//gcd(t,d) for t in k for _ in range(gcd(t,d))))]
                     for d in range(m+1)])
    ps = {shapes[0]:one}
    p = one
    rng = Random(n*325+89)
    gt = list(map(table,(a,b) if n==23 else (a,b,c)))
    for it in range(100000):
        p = p.translate(rng.choice(gt))
        k = shape(p,n)
        assert k in where
        ps.setdefault(k,p)
        if len(ps)==C:
            break
    assert len(ps)==C
    reps = [ps[k] for k in shapes]

    actions = {}
    for d in range(1,6):
        actions["%d-subsets"%d] = tuple(subset_fix(k,d) for k in shapes)
    for wt in (8,12):
        for infinity in ((False,True) if n==23 else (None,)):
            X = [x for x in code if x.bit_count()==wt and
                 (infinity is None or bool(x>>23)==infinity)]
            actions["Golay wt%d infinity=%s"%(wt,infinity)] = tuple(fixed(X,p) for p in reps)
    X = [x for x in code if x.bit_count()==12 and x<1<<23]
    allbits = (1<<24)-1
    actions["complementary dodecad pairs"] = tuple(
        sum(image(x,p) in (x,x^allbits) for x in X) for p in reps)

    def dot(v,w):
        t,r = divmod(sum(a*b*s for a,b,s in zip(v,w,mass)),N)
        assert not r
        return t

    for name,f in actions.items():
        assert dot(f,[1]*C)==1
        D = sum(s for s,t in zip(mass,f) if t==0)
        print("ACTUAL M%d"%n,name,"degree/rank",f[0],dot(f,f),"D/delta/gap",
              D,Fraction(D,N),325*D-89*N,"zero shapes",[names[j] for j,t in enumerate(f) if not t])
    print("Actual coset actions computed",flush=True)

    def basis(rows):
        B = hermite_normal_form(sp.Matrix(rows).T).T
        w = [isqrt(x<<16) for x in mass]
        W = sp.diag(*w)
        L = (B*W).lll(delta=sp.Rational(3,4))
        return [tuple(int(L[i,j])//w[j] for j in range(C)) for i in range(L.rows)]

    rows = list(actions.values())+[(1,)*C]
    # Induce the trivial character of each representative cyclic subgroup.
    for i,m in enumerate(orders):
        vals = [N*pmap[i][:m].count(j) for j in range(C)]
        assert all(v%(m*s)==0 for v,s in zip(vals,mass))
        rows.append(tuple(v//(m*s) for v,s in zip(vals,mass)))
    # Exterior powers of the natural permutation representation.
    exts = []
    for k in shapes:
        e = [1]+[0]*n
        for d in k:
            for j in range(n,d-1,-1):
                e[j] += (-1)**(d+1)*e[j-d]
        exts.append(e)
    rows += list(zip(*exts))
    paircount = sum(num)-C
    expected = 2**paircount
    oldindex = None
    for step in range(6):
        B = basis(rows)
        gram = sp.Matrix([[dot(x,y) for y in B] for x in B])
        det = int(gram.det())
        index = isqrt(det//expected)
        assert det == expected*index*index
        print("M%d rational character lattice: step, index, LLL norms:"%n,
              step,index,[dot(x,x) for x in B],flush=True)
        if index==1 or index==oldindex:
            break
        oldindex = index
        rows = list(B)
        for i,x in enumerate(B):
            for y in B[:i+1]:
                rows.append(tuple(v*w for v,w in zip(x,y)))
            ex = [(1,)*C]
            for k in range(1,8):
                v = tuple(sum((-1)**(d-1)*ex[k-d][j]*x[pmap[j][d%orders[j]]]
                              for d in range(1,k+1)) for j in range(C))
                assert all(t%k==0 for t in v)
                ex.append(tuple(t//k for t in v))
            rows += ex[2:]

    # Enumerate every vector of squared character norm <= 2, exactly.
    mu = [[Fraction(0) for _ in B] for _ in B]
    diag = []
    for i in range(C):
        for j in range(i):
            mu[i][j] = (int(gram[i,j])-sum(mu[i][k]*mu[j][k]*diag[k] for k in range(j)))/diag[j]
        diag.append(Fraction(int(gram[i,i]))-sum(mu[i][k]**2*diag[k] for k in range(i)))
    short = {1:set(),2:set()}
    coeff = [0]*C
    def visit(i,left):
        if i<0:
            norm = 2-left
            if norm in (1,2):
                v = tuple(sum(t*x[j] for t,x in zip(coeff,B)) for j in range(C))
                if v[0]>0:
                    short[int(norm)].add(v)
            return
        shift = sum((coeff[j]*mu[j][i] for j in range(i+1,C)),Fraction(0))
        bnd = left/diag[i]
        radius = isqrt(bnd.numerator//bnd.denominator)+1
        center = (-shift).__floor__()
        for t in range(center-radius,center+radius+2):
            rem = left-(t+shift)**2*diag[i]
            if rem>=0:
                coeff[i] = t
                visit(i-1,rem)
    visit(C-1,Fraction(2))
    real = sorted(short[1],key=lambda x:(x[0],x))
    pairs = sorted((x for x in short[2] if all(dot(x,y)==0 for y in real)),key=lambda x:(x[0],x))
    print("M%d norm-one degrees:"%n,[x[0] for x in real],
          "orthogonal norm-two degrees:",[x[0] for x in pairs],flush=True)
    if index!=1:
        return
    assert len(real)+len(pairs)==C and len(pairs)==paircount
    irr = sorted([(1,x) for x in real]+[(2,x) for x in pairs],key=lambda t:(t[1][0],t[1]))
    assert irr[0]==(1,(1,)*C)
    for s,x in irr:
        print("IRR",n,s,*x)
    divs = [[k for k in range(1,m+1) if m%k==0] for m in orders]
    degrees = ([23,253,506] if n==23 else [24,276,759,2024])
    for degree in degrees:
        h = N//degree
        sample = [(name,f) for name,f in actions.items() if f[0]==degree]
        assert sample
        def screen(rank=None,absent=frozenset()):
            survivors = {}
            totals = [0,0,0]
            choices = [(s,x) for s,x in irr[1:] if x[0]<degree]
            def rec(i,d,r,v):
                if d==0:
                    if rank is not None and r!=rank:
                        return
                    totals[0]+=1
                    if min(v)<0 or any(t and (h%m or m in absent) for t,m in zip(v,orders)):
                        return
                    if any(h*t%z for t,z in zip(v,Z)):
                        return
                    totals[1]+=1
                    for j,ds in enumerate(divs):
                        exact = {}
                        for k in ds:
                            t = v[pmap[j][k]]-sum(y for e,y in exact.items() if k%e==0)
                            if t<0 or t%k:
                                return
                            exact[k] = t
                    totals[2]+=1
                    survivors[tuple(v)] = sum(w for w,t in zip(mass,v) if not t)
                    return
                if i==len(choices) or choices[i][1][0]>d:
                    return
                s,x = choices[i]
                end = d//x[0]
                if rank is not None:
                    end = min(end,isqrt((rank-r)//s))
                for t in range(end+1):
                    rec(i+1,d-t*x[0],r+s*t*t,[a+t*b for a,b in zip(v,x)])
            rec(0,degree-1,1,[1]*C)
            assert survivors
            D = min(survivors.values())
            print("SCREEN M%d"%n,degree,"rank",rank,"absent",sorted(absent),
                  "stage counts",totals,"min",Fraction(D,N),"min gap",325*D-89*N,
                  "strict",sum(325*t<89*N for t in survivors.values()),flush=True)
            return survivors
        wide = screen()
        for name,f in sample:
            tight = screen(dot(f,f),set(orders)-{m for m,t in zip(orders,f) if t})
            assert f in wide and f in tight
            print("Matched",name,[(x[0],dot(x,f)//s) for s,x in irr if dot(x,f)])

for n in (23,24):
    compute(n)
```
