```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement

# For B=(p,q), Jacobi-Trudi and two applications of Pieri give an SL2
# invariant count. Each intermediate row endpoint varies independently in
# [max(A_i,V_{i+1}), min(V_i,A_{i-1})], with no upper A bound for i=1.
def sides(A, B, V):
    n = len(V)
    a = A + (0,) * (n - len(A))
    return tuple((min(V[i], a[i-1]) if i else V[i])
                 - max(a[i], V[i+1] if i+1 < n else 0)
                 for i in range(n)) + (B[0]-B[1],)

@cache
def invariant_sorted(x):
    s = sum(x)
    if s % 2:
        return 0
    k = s//2
    f = [1] + [0]*k
    for v in x:
        g = []
        u = 0
        for j in range(k+1):
            u += f[j] - (f[j-v-1] if j > v else 0)
            g.append(u)
        f = g
    return f[k] - (f[k-1] if k else 0)

def inv(x):
    return 0 if min(x, default=0) < 0 else invariant_sorted(tuple(sorted(t for t in x if t)))

# Independent LR tableaux DP: record the number of ones above the current
# row. Read its twos before its ones for the lattice-word test.
def tableaux(A, B, V):
    a = A + (0,)*(len(V)-len(A))
    p,q = B
    assert sum(V)-sum(a) == p+q
    f = {0:1}
    boxes = 0
    for i, v in enumerate(V):
        boxes += v-a[i]
        lo = max(0, (V[i+1] if i+1<len(V) else 0)-a[i])
        hi = (min(v,a[i-1]) if i else v)-a[i]
        g = Counter()
        for u, c in f.items():
            for t in range(max(lo, boxes-2*u), min(hi, p-u)+1):
                g[u+t] += c
        f = g
    return f.get(p,0)

def parts(n, h, w):
    if n == 0:
        yield ()
    elif h:
        for i in range(min(n,w), (n+h-1)//h-1, -1):
            for r in parts(n-i,h-1,i):
                yield (i,)+r

def sc(x,m):
    return tuple(m*t for t in x)

@cache
def targets(n,h,w):
    out=[]
    for T in parts(n,h,w):
        if len(set(T))==3:
            out.append((T,tuple(i for i,t in enumerate(T) if i+1==len(T) or t>T[i+1])))
    return out

triples = hits = coeffs = 0
sample = None
for h in range(3,6):
    for a0 in combinations_with_replacement(range(1,5),h):
        A = a0[::-1]
        for p in range(1,6):
            for q in range(1,p+1):
                B = p,q
                for T,R in targets(sum(A)+p+q+1,h+2,A[0]+p):
                    if len(T)<h or any(a>t for a,t in zip(A,T)):
                        continue
                    triples += 1
                    D = sides(A,B,T)
                    E = []
                    for r in R:
                        v = tuple(t-(i==r) for i,t in enumerate(T))
                        x = sides(A,B,v)
                        step = tuple(b-a for a,b in zip(D,x))
                        assert sum(map(abs,step)) == 1
                        c = tableaux(A,B,v)
                        assert c == inv(x)
                        E.append((step,x,c))
                        coeffs += 1
                    assert len({e[0] for e in E}) == 3
                    if any(c!=1 for _,_,c in E):
                        continue
                    v = tuple(3*t-(i in R) for i,t in enumerate(T))
                    x = sides(sc(A,3),sc(B,3),v)
                    assert x == tuple(map(sum,zip(*(y for _,y,_ in E))))
                    assert tableaux(sc(A,3),sc(B,3),v) == inv(x) == 1
                    coeffs += 1
                    hits += 1
                    if sample is None or sum(t>0 for t in x)>sample[0]:
                        sample=(sum(t>0 for t in x),A,B,T,D,[step for step,_,_ in E],x)
print("Two-row strip reduction vs direct LR tableaux:",triples,"triples,",hits,
      "unit-corner hits,",coeffs,"individual coefficients checked; largest-support witness",sample)

# Test the rank/width-independent obstruction in a *superset* of the side
# vectors from skew diagrams. At most three new coordinates can be activated,
# so three padded zeros suffice, even for arbitrarily many unused row indices.
totals=Counter()
reductions=Counter()
for m in range(1,9):
    for base in combinations_with_replacement(range(1,7),m):
        if sum(base)%2==0:
            continue
        d=base+(0,0,0)
        totals["baselines"]+=1
        unit=[]
        for i in range(len(d)):
            for sign in (-1,1):
                if d[i]+sign<0:
                    continue
                x=list(d); x[i]+=sign
                if inv(x)==1:
                    unit.append(tuple(x))
        for a,b,c in combinations(unit,3):
            totals["unit_neighbor_triples"]+=1
            y=tuple(i+j+k for i,j,k in zip(a,b,c))
            C=inv(y)
            if C!=1:
                print("ABSTRACT EXCEPTION",d,a,b,c,y,C)
                raise AssertionError("examine whether the three signed moves come from corners")
            if sum(t>0 for t in y)<=3:
                reductions["at_most_three_positive_sides"]+=1
            else:
                assert 2*max(y)==sum(y)
                reductions["common_saturated_polygon_inequality"]+=1
print("Abstract signed-unit-neighbor test:",dict(totals),dict(reductions))
```
