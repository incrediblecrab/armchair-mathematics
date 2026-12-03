```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb
from fractions import Fraction

T = ((1,9),(2,9),(2,8),(3,8),(3,7),(4,7),(4,6))
V = (2,7)
Z = (0,)*7
E = tuple(tuple(int(i == j) for i in range(7)) for j in range(7))
d = tuple(a+b for a,b in zip(E[2],E[4]))
one = {Z: 1}
weights = ((1,4),(1,2),(1,1),(2,1),(4,1))

def crosses(u,v):
    a,b = u
    c,e = v
    return a<c<b<e or c<a<e<b

def mul(P,Q):
    out = defaultdict(int)
    for u,a in P.items():
        for v,b in Q.items():
            out[tuple(i+j for i,j in zip(u,v))] += a*b
    return dict(out)

@cache
def p(u):
    a,b = u
    if b-a in (1,9):
        return one
    if u in T:
        return {E[T.index(u)]: 1}
    v = next(v for v in T if crosses(u,v))
    i,j,k,l = sorted(u+v)
    P = Counter(mul(p((i,j)),p((k,l))))
    P.update(mul(p((i,l)),p((j,k))))
    e = E[T.index(v)]
    return {tuple(i-j for i,j in zip(w,e)): c for w,c in P.items()}

assert p(V) == {tuple(-i for i in E[3]):1,
                tuple(i-j for i,j in zip(d,E[3])):1}
arcs = [u for u in combinations(range(10),2)
        if u[1]-u[0] not in (1,9) and u not in T and u!=V and not crosses(u,V)]
inside = lambda u: 2 <= u[0] and u[1] <= 7
assert len(arcs)==12 and sum(map(inside,arcs))==6

def products(factors=(), start=0, Q=one):
    if any(map(inside,factors)) and not all(map(inside,factors)):
        yield factors,Q
    if len(factors)<4:
        for i in range(start,len(arcs)):
            u = arcs[i]
            if not any(crosses(u,v) for v in factors):
                yield from products(factors+(u,),i,mul(Q,p(u)))

def planes(Q,j):
    groups = defaultdict(list)
    for z,c in Q.items():
        key = list(z)
        key[4] -= z[2]
        key[2] = key[j] = 0
        groups[tuple(key)].append((z,c))
    for terms in groups.values():
        b = terms[0][0]
        pts = [(z[j]-b[j],b[2]-z[2],c) for z,c in terms]
        q0 = min(q for q,s,c in pts)
        s0 = min(s for q,s,c in pts)
        m = max(s for q,s,c in pts)-s0
        rows = [[0]*(m+1) for _ in range(max(q for q,s,c in pts)-q0+1)]
        for q,s,c in pts:
            assert not rows[q-q0][s-s0]
            rows[q-q0][s-s0] = c
        yield b,q0,s0,tuple(map(tuple,rows))

def apply(rows,w):
    return [sum(c*v for c,v in zip(row,w)) for row in rows]

def binw(D,H,m):
    return [comb(D,H+s) if 0<=H+s<=D else 0 for s in range(m+1)]

@cache
def screen(rows):
    m = len(rows[0])-1
    triples = 0
    for a,b in weights:
        vals = apply(rows,[a**s*b**(m-s) for s in range(m+1)])
        for i in range(1,len(vals)-1):
            L,C,R = vals[i-1:i+2]
            triples += int(L*R>0)
            if C*C < L*R:
                return ('limit-hit',a,b,i)

    # Every binomial weighting is positive on an interval of column indices.
    for lo in range(m+1):
        for hi in range(lo,m+1):
            nz = [i for i,row in enumerate(rows) if any(row[lo:hi+1])]
            for i,j in zip(nz,nz[1:]):
                if j>i+1:
                    return ('gap',hi-lo,-lo,(i,i+1,j))

    # Sufficient all-D test. At constant s+t the weights w_s*w_t
    # are largest at the middle for every log-concave interval weight w.
    # Nonnegative sums over every centered subinterval suffice by summation by parts.
    certified = True
    for i in range(1,len(rows)-1):
        L,C,R = rows[i-1:i+2]
        for n in range(2*m+1):
            acc = 0
            for s in range(n//2,max(0,n-m)-1,-1):
                t = n-s
                acc += C[s]*C[t]-L[s]*R[t]
                if s!=t:
                    acc += C[t]*C[s]-L[t]*R[s]
                if acc<0:
                    certified = False

    best = None
    if len(rows)>=3:
        for H in range(-m,33):
            vals = apply(rows,binw(32,H,m))
            for i in range(1,len(vals)-1):
                L,C,R = vals[i-1:i+2]
                if L*R:
                    if C*C < L*R:
                        return ('finite-hit',32,H,(i-1,i,i+1))
                    if best is None or L*R*best[1]**2 > best[0]*best[2]*C*C:
                        best = (L,C,R,H,i)
    return ('ok',triples,certified,best)

def expt(b,j,q,D,h):
    return tuple(b[k]+q*E[j][k]-D*E[3][k]+h*d[k] for k in range(7))

def verify(Q,target,D):
    ans = 0
    for z,c in Q.items():
        k = target[2]-z[2]
        if 0<=k<=D and all(z[i]+k*d[i]-D*E[3][i]==target[i] for i in range(7)):
            ans += c*comb(D,k)
    return ans

def main():
    products_by_degree, classes, triples, uncert = Counter(),Counter(),Counter(),Counter()
    unresolved_shapes = set()
    closest = {}
    for F,Q in products():
        g = len(F)
        products_by_degree[g] += 1
        for j in (1,3,5):
            for b,q0,s0,rows in planes(Q,j):
                ans = screen(rows)
                classes[j+1] += 1
                if ans[0]!='ok':
                    if ans[0]=='limit-hit':
                        _,a,v,i = ans
                        inds = (i-1,i,i+1)
                        D = 1
                        while True:
                            h = D*v//(a+v)
                            vals = apply(rows,binw(D,h+s0,len(rows[0])-1))
                            if vals[i]**2 < vals[i-1]*vals[i+1]:
                                break
                            D *= 2
                    else:
                        _,D,H,inds = ans
                        h = H-s0
                    targets = [expt(b,j,q0+i,D,h) for i in inds]
                    coeff = [verify(Q,z,D) for z in targets]
                    assert coeff[1]**2 < coeff[0]*coeff[2]
                    print('FINITE WITNESS', 'T',T,'V',V,'D',D,'Q factors',F,
                          'direction',j+1,'targets',targets,'coefficients',coeff)
                    return
                _,n,ok,best = ans
                triples[j+1] += n
                if not ok:
                    uncert[j+1] += 1
                    unresolved_shapes.add(rows)
                if best:
                    L,C,R,H,i = best
                    ratio = Fraction(L*R,C*C)
                    if g not in closest or ratio>closest[g][0]:
                        closest[g] = (ratio,F,j+1,expt(b,j,q0+i,32,H-s0),(L,C,R))
    print('Mixed Q by degree:',dict(sorted(products_by_degree.items())))
    print('Nonempty classes by direction:',dict(classes))
    print('Positive-flank triples over five weights by direction:',dict(triples))
    print('Distinct row arrays:',screen.cache_info().currsize)
    print('Classes not certified for all D by centered sums:',dict(uncert),
          'distinct unresolved arrays:',len(unresolved_shapes))
    print('Every contiguous column window had interval q-support.')
    print('D=32 exact maxima of LR/C^2 by degree; Q, direction, center, triple:',closest)
    if unresolved_shapes:
        print('Example unresolved array:',min(unresolved_shapes,key=lambda x:(len(x)*len(x[0]),x)))

main()
```
