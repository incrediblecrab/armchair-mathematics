```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd

# Complete the nonparabolic Tits-group tests using only the computed
# ambient cyclic columns, the abstract maximal subgroups, and necessary
# conditions on their cyclic fusions. Keep every admissible fusion.
N = 17971200
ambient = [
    (1,N,1,1755,2925,[0]),
    (2,1536,11700,27,61,[0,1]), (2,10240,1755,91,45,[0,2]),
    (3,216,166400,0,9,[0,3]),
    (4,256,140400,3,5,[0,2,4]), (4,128,280800,7,5,[0,1,5]),
    (4,384,93600,15,13,[0,1,6]), (5,200,359424,5,0,[0,7]),
    (6,24,1497600,0,1,[0,1,3,8]),
    (8,64,1123200,1,1,[0,1,5,9]), (8,64,1123200,1,1,[0,1,5,10]),
    (8,64,1123200,3,1,[0,2,4,11]), (10,40,1797120,1,0,[0,2,7,12]),
    (12,24,2995200,0,1,[0,1,3,6,8,13]), (13,78,2764800,0,0,[0,14]),
    (16,32,4492800,1,1,[0,2,4,11,15])
]
assert sum(t[2] for t in ambient)==N
def phi(k): return sum(gcd(k,j)==1 for j in range(k))
def compose(g,h): return h.translate(g+bytes(range(len(g),256)))
def cycletype(g):
    rem = set(range(len(g)))
    cs = []
    while rem:
        i = next(iter(rem))
        n = 0
        while i in rem:
            rem.remove(i)
            n += 1
            i = g[i]
        cs.append(n)
    return tuple(sorted(cs))

def projective2(p, semilinear):
    # F_(p^2) = F_p[z]/(z^2-u) for u a nonsquare.
    q = p*p
    u = next(j for j in range(2,p) if pow(j,(p-1)//2,p)==p-1)
    def mul(a,b):
        x,y,v,w = a%p,a//p,b%p,b//p
        return (x*v+u*y*w)%p+p*((x*w+y*v)%p)
    def power(a,e):
        v = 1
        for _ in range(e%(q-1)): v = mul(v,a)
        return v
    g = next(a for a in range(1,q) if len({power(a,i) for i in range(q-1)})==q-1)
    minus = lambda a: (-a%p)+p*(-(a//p)%p)
    gens = [bytes([(a+1)%p+(a//p)*p for a in range(q)]+[q]),
            bytes([mul(power(g,1 if semilinear else 2),a) for a in range(q)]+[q]),
            bytes([q]+[minus(power(a,-1)) for a in range(1,q)]+[0])]
    if semilinear:
        gens.append(bytes([a%p+p*(-(a//p)%p) for a in range(q)]+[q]))
    return gens

def linear3_graph():
    def norm(v):
        a = next(x for x in v if x%3)%3
        return tuple(x*a%3 for x in v)
    pts = sorted({norm(v) for v in product(range(3),repeat=3) if any(v)})
    def perms(f):
        return [pts.index(norm(f(*v))) for v in pts]
    cyc = perms(lambda x,y,z:(y,z,x))
    a = perms(lambda x,y,z:(x+y,y,z))
    b = perms(lambda x,y,z:(x,y-x,z))
    return [bytes(cyc+[j+13 for j in cyc]),bytes(a+[j+13 for j in b]),
            bytes(list(range(13,26))+list(range(13)))]

def local5():
    # Matrices i,j in SL2(5) generating Q8; the 4.A4 subgroup consists
    # of the scalar multiples of the binary tetrahedral subgroup.
    def prod(A,B):
        a,b,c,d=A
        e,f,g,h=B
        return tuple(x%5 for x in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
    e = (1,0,0,1)
    i = (0,1,4,0)
    j = (2,0,0,3)
    ij = prod(i,j)
    t = tuple(3*(a+b+c+d)%5 for a,b,c,d in zip(e,i,j,ij))
    def affine(A,u,v):
        a,b,c,d = A
        return bytes(((a*x+b*y+u)%5)*5+(c*x+d*y+v)%5 for x,y in product(range(5),repeat=2))
    return [affine(A,0,0) for A in [i,j,t,(2,0,0,2)]]+[affine(e,1,0)]

def analyse(name,gens,h):
    d = len(gens[0])
    I = bytes(range(d))
    elts,ix = [I],{I:0}
    for v in elts:
        for s in gens:
            w = compose(s,v)
            if w not in ix:
                ix[w] = len(elts)
                elts.append(w)
    assert len(elts)==h
    cl = [-1]*h
    cg = []
    for s in gens:
        si = bytes(s.index(i) for i in range(d))
        cg.append([ix[compose(s,compose(w,si))] for w in elts])
    reps = []
    for i in range(h):
        if cl[i]>=0: continue
        label = len(reps)
        reps.append(i)
        todo = [i]
        cl[i] = label
        for a in todo:
            for c in cg:
                b = c[a]
                if cl[b]<0:
                    cl[b] = label
                    todo.append(b)
    def powers(s):
        pw = [0]
        t = s
        while t:
            pw.append(t)
            t = ix[compose(elts[s],elts[t])]
        return pw
    counts = Counter(cl)
    local,rat = [],{}
    for s in sorted(reps,key=lambda s:len(powers(s))):
        if cl[s] in rat: continue
        pw = powers(s)
        k = len(pw)
        cc = {cl[pw[j]] for j in range(k) if gcd(j,k)==1}
        w = sum(counts[c] for c in cc)
        label = len(local)
        for c in cc: rat[c] = label
        norm,r = divmod(h*phi(k),w)
        assert not r
        local.append((k,norm,w,[rat[cl[pw[(k//a)%k]]] for a in range(1,k+1) if k%a==0]))
    assert sum(t[2] for t in local)==h
    possible = Counter()
    witnesses = {}
    solutions = 0
    def dfs(fusion):
        nonlocal solutions
        i = len(fusion)
        if i<len(local):
            k,norm,w,ds = local[i]
            for j,(a,n,_,_,_,ads) in enumerate(ambient):
                if a==k and n%norm==0 and [fusion[b] for b in ds[:-1]]==ads[:-1]:
                    dfs(fusion+[j])
            return
        weight = [0]*len(ambient)
        for j,t in zip(fusion,local):
            weight[j] += t[2]
        row = []
        for v,(k,n,_,_,_,_) in zip(weight,ambient):
            m,r = divmod(v*n,h*phi(k))
            if r: return
            row.append(m)
        assert sum(m*t[2] for m,t in zip(row,ambient))==N
        # The restrictions of both concrete parabolic actions and their
        # Cartesian products to H must have integral numbers of orbits.
        for a in range(5):
            for b in range(5):
                if sum(t[2]*ambient[j][3]**a*ambient[j][4]**b for j,t in zip(fusion,local))%h:
                    return
        # The permutation character of G/H itself satisfies the same
        # integer-orbit tests on tuples, including mixed parabolic tuples.
        for c in (1,2,3):
            for a,b in ((0,0),(1,0),(0,1),(1,1)):
                if sum(t[2]*m**c*t[3]**a*t[4]**b for m,t in zip(row,ambient))%N:
                    return
        omitted = tuple(j for j,m in enumerate(row) if not m)
        D = sum(ambient[j][2] for j in omitted)
        possible[D] += 1
        witnesses[D] = omitted
        solutions += 1
    dfs([])
    assert solutions,(name,local)
    print(name,"index",N//h,"local cyclic classes",len(local),"admissible fusions",solutions,
          "possible (D,delta)",[(D,str(Fraction(D,N))) for D in sorted(possible)],
          "minimum excess numerator 325D-89|G|",325*min(possible)-89*N,flush=True)
    if len(possible)==1:
        D, = possible
        print("Exact D",D,"one compatible omitted-column list",witnesses[D],flush=True)
    assert 325*min(possible)>89*N
analyse("L3(3):2",linear3_graph(),11232)
analyse("L2(25)",projective2(5,False),7800)
analyse("Aut(A6)",projective2(3,True),1440)
analyse("5^2:4A4",local5(),1200)
```
