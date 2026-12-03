```python
from collections import Counter
from functools import cache
from itertools import product

# Closed-form degree and edge certificate for the entire (3,6,infinity)
# single-middle family. No inference from repeated numerical values.
class Dihedral:
    def __init__(self, d, m):
        self.d, self.m = d, m
        self.rep = {}
        for length in range(m+1):
            for start in range(2):
                w = ''.join(('b'+d)[(i+start)%2] for i in range(length))
                self.rep.setdefault(self.key(w), w)
        assert len(self.rep) == 2*m

    def key(self, w):
        k, f = 0, 1
        for s in w:
            k, f = (k+f*(s==self.d)) % self.m, -f
        return k, f

    @cache
    def norm(self, w):
        return self.rep[self.key(w)]

    @cache
    def down(self, w):
        return tuple(self.norm(w[:i]+w[i+1:]) for i in range(len(w)))

    @cache
    def interval(self, w):
        S = {''}
        for s in w:
            S |= {self.norm(p+s) for p in S}
        return S

A, C = Dihedral('a',3), Dihedral('c',6)

@cache
def base(t):
    p,q = t
    pb = A.norm(p+'b')
    return (pb,C.norm('b'+q)) if len(pb)<len(p) else t

@cache
def exits(t):
    p,q = t
    return ((A.norm(p+'a'),q), (p,C.norm('c'+q)))

@cache
def capdown(t, atbase):
    p,q = t
    v = [(u,q) for u in A.down(p)] + [(p,u) for u in C.down(q)]
    if atbase:
        v = list(map(base,v))
    assert len(set(v)) == len(v) == len(p)+len(q)
    return v

def r(t):
    return sum(map(len,t))

def capup(S, atbase):
    up = Counter(x for y in S for x in capdown(y,atbase))
    assert set(up) <= S
    return up

def layers(L,R):
    cost = {}
    for p,q in product(A.interval(L), C.interval(R)):
        for i,j in product(range(2),repeat=2):
            t = (A.norm(p+'a'*i), C.norm('c'*j+q))
            cost[t] = min(i+j,cost.get(t,3))
    return [{t for t,k in cost.items() if k<=d} for d in range(3)]

def certify(L,R):
    D = len(L)+len(R)
    S = layers(L,R)
    # m>0 identifies the vertex (p,q) with p(ca)^m q. Different triples
    # cannot be braid-connected across either c|a seam. For m=0 use the
    # right-b-minimal p; equality in A*C2 C is exactly this normalization.
    # Write d=n-m. The allowed cap pairs form S[min(d,2)].
    F = [Counter(x for y in Sd for x in exits(y)) for Sd in S]
    FB = [Counter(base(x) for y in Sd for x in exits(y)) for Sd in S]
    assert set(F[2]) == S[2] and all(k==2 for k in F[2].values())
    Q = []
    for d,Sd in enumerate(S):
        U = capup(Sd,False)
        # One-letter deletion in a HIGHER middle produces each of its
        # two exit cap pairs once at this middle length.
        Q.append({x: U[x]+sum(F[j][x] for j in range(d))-(2*d+D-r(x)) for x in Sd})
        assert min(Q[-1].values())>=0
    # Consequently the displayed formula for Q[2] is EXACT at every
    # d>=2: each additional layer adds two neighbors and two to corank.
    def baseq(n):
        B = {base(t) for t in S[min(n,2)]}
        U = capup(B,True)
        return {x: U[x]+sum(FB[min(j,2)][x] for j in range(n))-(2*n+D-r(x)) for x in B}

    B2 = baseq(2)
    slope = {x: FB[2][x]-2 for x in B2}
    assert set(slope.values()) <= {0,2}
    assert min(B2.values())>=0
    # For ALL n>=2, baseq(n)=B2+(n-2)*slope, by the sum above.
    # Thus its positive support is constant at least from n=3 onward.
    def verify(n,tail):
        Qb = baseq(n)
        assert min(Qb.values())>=0
        if n>=2:
            assert Qb == {x:B2[x]+(n-2)*slope[x] for x in B2}
        if tail:
            assert n==4 and all(Qb[x]>0 or slope[x]==0 for x in Qb)
        types = {-1:set(Qb)}
        types.update({i:S[i] for i in range(min(n,3))})
        q = {(-1,x):v for x,v in Qb.items()}
        q.update({(i,x):Q[i][x] for i in types if i>=0 for x in types[i]})
        edges = set()
        for i,Ti in types.items():
            for y in Ti:
                for x in capdown(y,i==-1):
                    edges.add(((i,x),(i,y)))
                if i>=0:
                    for x in exits(y):
                        edges.add(((-1,base(x)),(i,y)))
                        for j in range(i+1,min(n,3)):
                            edges.add(((j,x),(i,y)))
                        # A deletion from one bulk layer to another is the
                        # only additional type of edge at arbitrary n>=4.
                        if i==2 and tail:
                            edges.add(((2,x),(2,y)))
        violations = sum(q[x]==0 and q[y]>0 for x,y in edges)
        assert violations==0, (L,R,n,next((x,y) for x,y in edges if q[x]==0<q[y]))
        return len(q), sum(v>0 for v in q.values()), len(edges), violations

    cert = [verify(n,n==4) for n in range(1,5)]
    # For n>=4, base, collar 0 and collar 1 occur once, and bulk occurs
    # n-2 times. Reinsert multiplicity only AFTER certifying the edge types.
    nv0 = len(B2)+len(S[0])+len(S[1])
    np0 = sum(v>0 for v in baseq(4).values()) + sum(v>0 for d in (0,1) for v in Q[d].values())
    nv1,np1 = len(S[2]),sum(v>0 for v in Q[2].values())
    return cert,(nv0,nv1,np0,np1),Counter(slope.values())

rows = [[0]*4 for _ in range(4)]
formula = [0]*4
slopes = Counter()
for L,R in product(A.rep.values(),C.rep.values()):
    cert,counts,sl = certify(L,R)
    for row,v in zip(rows,cert):
        for i,k in enumerate(v): row[i] += k
    for i,k in enumerate(counts): formula[i] += k
    slopes.update(sl)
for n,row in zip(('1','2','3','all n>=4'),rows):
    print(n, 'vertex types / positive types / directed edge types / zero-to-positive:', *row)
v0,v1,p0,p1 = formula
print('All 72 tops combined, for every n>=4: vertices =',v0,'+ (n-2)*',v1,
      '; positives =',p0,'+ (n-2)*',p1)
print('Base defect slopes, slope : cap/base-vertex pairs:',sorted(slopes.items()))
```
