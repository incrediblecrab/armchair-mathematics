```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from random import Random

import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

def tab(p):
    return p.ljust(256, b"\0")

def inv(p):
    q = bytearray(len(p))
    for j,k in enumerate(p):
        q[k] = j
    return bytes(q)

def image(x,p):
    y = 0
    while x:
        t = x & -x
        y |= 1 << p[t.bit_length()-1]
        x ^= t
    return y

def induced(p,X):
    return bytes(X.index(p[i]) for i in X)

def independent(perms, order):
    gens = []
    G = None
    for p in perms:
        g = Permutation(list(p))
        if G is None or not G.contains(g):
            gens.append(g)
            G = PermutationGroup(gens)
            if G.order()==order:
                return [bytes(g.array_form) for g in gens]
    raise ValueError(("generator order", G.order() if G else None, order))

a = bytes(list(range(1,23))+[0,23])
b = bytearray(range(24))
for cyc in [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]:
    for i,j in zip(cyc,cyc[1:]+cyc[:1]):
        b[i-1] = j-1
b = bytes(b)
c = bytes([23]+[(-pow(j,-1,23))%23 for j in range(1,23)]+[0])
one = bytes(range(24))
poly = sum(1<<j for j in (11,10,6,5,4,2,0))
code = [0]
for j in range(12):
    code += [x ^ (poly<<j) for x in code]
twelve = min(x|((x.bit_count()%2)<<23) for x in code if x.bit_count() in (11,12))
X = tuple(i for i in range(24) if twelve>>i&1)
Y = tuple(i for i in range(24) if i not in X)
assert len(X)==len(Y)==12
ts = {twelve:one}
queue = [twelve]
gt = list(map(tab,(a,b,c)))
for x in queue:
    for g in gt:
        y = image(x,g)
        if y not in ts:
            ts[y] = ts[x].translate(g)
            queue.append(y)
assert len(ts)==2576
ti = {x:tab(inv(v)) for x,v in ts.items()}
gens12 = independent((ts[x].translate(g).translate(ti[image(x,g)]) for x in queue for g in gt),95040)
K = PermutationGroup([Permutation(list(g)) for g in gens12]).stabilizer(X[0])
assert K.order()==7920
gens11 = independent((bytes(g.array_form) for g in K.generators),7920)

def run(n, gens, N, degrees):
    gt = list(map(tab,gens))
    gi = list(map(inv,gens))
    elems, cls = [one], {one:-1}
    for x in elems:
        for g in gt:
            y = x.translate(g)
            if y not in cls:
                cls[y] = -1
                elems.append(y)
    assert len(elems)==N
    reps, sizes = [], []
    for x in elems:
        if cls[x]>=0:
            continue
        j = len(reps)
        reps.append(x)
        orb = [x]
        cls[x] = j
        for y in orb:
            for g,h in zip(gt,gi):
                z = h.translate(tab(y.translate(g)))
                if cls[z]<0:
                    cls[z] = j
                    orb.append(z)
        sizes.append(len(orb))
    C = len(reps)
    Z = [N//s for s in sizes]
    P = []
    for x in reps:
        q,tx,v = one,tab(x),[0]
        while True:
            q = q.translate(tx)
            v.append(cls[q])
            if q==one:
                break
        P.append(v)
    orders = [len(v)-1 for v in P]
    print("M%d classes (id,order,centralizer):"%n,list(zip(range(C),orders,Z)),flush=True)

    rat = sorted({tuple(sorted({v[i] for i in range(1,m+1) if gcd(i,m)==1}))
                  for v,m in zip(P,orders)})
    ri = {i:j for j,o in enumerate(rat) for i in o}
    rm = [sum(sizes[i] for i in o) for o in rat]
    inverse = [cls[inv(p)] for p in reps]
    rng = Random(n*325+89)
    while True:
        coeff = [rng.randrange(1,10**7) for _ in rat]
        weights = [coeff[ri[i]] for i in range(C)]
        A = []
        for x in reps:
            row,tx = [0]*C,tab(x)
            for y,j in cls.items():
                row[inverse[j]] += weights[cls[y.translate(tx)]]
            A.append(row)
        B = sp.Matrix([[sum(A[o[0]][i] for i in u) for u in rat] for o in rat])
        eig = B.eigenvects()
        if len(eig)==len(rat):
            break
    A = sp.Matrix(A)
    irr = []
    for lam,mt,vs in eig:
        assert mt==1 and lam.is_Integer
        s = C-(A-lam*sp.eye(C)).rank()
        v = [a/vs[0][ri[0]] for a in vs[0]]
        dd = N/(s*sum(m*a*a for m,a in zip(rm,v)))
        d = isqrt(int(dd))
        assert d*d==dd
        w = [s*d*v[ri[i]] for i in range(C)]
        assert all(t.is_Integer for t in w)
        irr.append((s,tuple(map(int,w))))
    irr.sort(key=lambda t:(t[1][0],t[1]))
    def dot(v,w):
        t,r = divmod(sum(a*b*m for a,b,m in zip(v,w,sizes)),N)
        assert not r
        return t
    triv = (1,)*C
    assert irr[0]==(1,triv) and sum(x[0]**2//s for s,x in irr)==N
    assert all(dot(x,y)==(s if i==j else 0) for i,(s,x) in enumerate(irr)
               for j,(_,y) in enumerate(irr))
    print("Galois orbit size and degree sum",n,[(s,v[0]) for s,v in irr])

    actual = {}
    def record(label,v):
        v = tuple(v)
        if v in actual or v[0] not in degrees or dot(v,triv)!=1:
            return
        rank = dot(v,v)
        actual[v] = label
        zero = [i for i,t in enumerate(v) if not t]
        D = sum(sizes[i] for i in zero)
        print("ACTUAL",n,label,"degree/rank",v[0],rank,"D/delta/gap",D,Fraction(D,N),
              325*D-89*N,"zero (order,centralizer)",[(orders[i],Z[i]) for i in zero],flush=True)

    def subset_count(p,S,k):
        q = induced(p,S)
        seen = set()
        v = [1]+[0]*k
        for i in range(len(S)):
            if i in seen:
                continue
            d = 0
            while i not in seen:
                seen.add(i)
                d += 1
                i = q[i]
            for j in range(k,d-1,-1):
                v[j] += v[j-d]
        return v[-1]

    S0 = X if n==12 else X[1:]
    for i,S in enumerate((S0,Y)):
        for k in range(1,5):
            record(f"dodecad {i}, {k}-subsets",[subset_count(x,S,k) for x in reps])
    record("ordered cross-dodecad pairs",
           [subset_count(x,S0,1)*subset_count(x,Y,1) for x in reps])

    def from_H(H):
        h = len(H)
        hist = Counter(cls[t] for t in H)
        assert all(Z[i]*hist[i]%h==0 for i in range(C))
        return tuple(Z[i]*hist[i]//h for i in range(C))

    for i,x in enumerate(reps):
        if sizes[i] in degrees:
            tx = tab(x)
            centralizer = [y for y in elems if y.translate(tx)==x.translate(tab(y))]
            assert len(centralizer)==Z[i]
            record(f"centralizer of class {i}",from_H(centralizer))

    # Obtain order-660 stabilizers without assuming fusion, including ones
    # not contained in a point stabilizer of either dodecad.
    x = reps[orders.index(11)]
    if N//660 in degrees:
        subgroups = set()
        for t in elems:
            if orders[cls[t]]!=2 or orders[cls[x.translate(tab(t))]]!=3:
                continue
            S = list(map(tab,(x,t)))
            H, seen = [one],{one}
            for h in H:
                for g in S:
                    y = h.translate(g)
                    if y not in seen:
                        seen.add(y)
                        H.append(y)
                if len(H)>660:
                    break
            if len(H)==660:
                f = from_H(H)
                subgroups.add(f)
                record(f"order-660 subgroup generated by 11- and 2-elements, product order 3",f)
        assert subgroups
    divs = [[k for k in range(1,m+1) if m%k==0] for m in orders]
    for degree in degrees:
        h,r = divmod(N,degree)
        assert not r
        floor = sum(s for s,m in zip(sizes,orders) if h%m)
        matches = [f for f in actual if f[0]==degree]
        if 325*floor>=89*N:
            print("ORDER FLOOR",n,degree,Fraction(floor,N),"actual characters found",len(matches))
            continue
        choices = list(reversed([(s,x) for s,x in irr[1:] if x[0]<degree]))
        def screen(rank=None,absent=frozenset()):
            survivors = {}
            totals = [0,0,0]
            suffix = [0]*(len(choices)+1)
            for i in reversed(range(len(choices))):
                suffix[i] = gcd(suffix[i+1],choices[i][1][0])
            def visit(i,d,r,v):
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
                            t = v[P[j][k]]-sum(y for e,y in exact.items() if not k%e)
                            if t<0 or t%k:
                                return
                            exact[k] = t
                    totals[2]+=1
                    survivors[v] = sum(w for w,t in zip(sizes,v) if not t)
                    return
                if i==len(choices) or d%suffix[i]:
                    return
                s,x = choices[i]
                end = d//x[0]
                if rank is not None:
                    end = min(end,isqrt((rank-r)//s))
                for t in range(end+1):
                    visit(i+1,d-t*x[0],r+s*t*t,v if not t else tuple(a+t*b for a,b in zip(v,x)))
            visit(0,degree-1,1,triv)
            assert survivors and len(survivors)==totals[-1]
            D = min(survivors.values())
            print("SCREEN",n,degree,"rank",rank,"absent",sorted(absent),"stages",totals,
                  "min D/delta/gap",D,Fraction(D,N),325*D-89*N,
                  "strict",sum(325*t<89*N for t in survivors.values()),flush=True)
            return survivors
        wide = screen()
        for f in matches:
            tight = screen(dot(f,f),set(orders)-{m for t,m in zip(f,orders) if t})
            assert f in wide and f in tight
            print("MATCH",n,degree,actual[f],[(x[0],dot(f,x)//s) for s,x in irr if dot(f,x)])
    more = [(d,N//d) for d in sp.divisors(N) if d>1 and d not in degrees
            and 325*sum(s for s,m in zip(sizes,orders) if (N//d)%m)<89*N]
    print("Additional divisor indices not excluded by order alone:",n,more,flush=True)

run(11,gens11,7920,(11,12,55,66,165))
run(12,gens12,95040,(12,66,144,220,396,495))
```
