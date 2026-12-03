```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from operator import add

T = ((0,2), (2,4), (2,5), (0,5), (5,8), (5,7), (0,8))
h = (1,1,0,0,0,-1,1)
zero = (0,)*7
one = {zero: 1}
dirs = (2,3,4)

def crosses(e, f):
    a,b = e
    c,d = f
    return a < c < b < d or c < a < d < b

def mul(P, Q):
    R = defaultdict(int)
    for u,m in P.items():
        for v,n in Q.items():
            R[tuple(map(add, u, v))] += m*n
    return dict(R)

@cache
def p(i,j):
    if j == i+1 or (i,j) == (0,9):
        return one
    if (i,j) in T:
        return {tuple(int(e == (i,j)) for e in T): 1}
    k = next(k for k,e in enumerate(T) if crosses((i,j), e))
    a,b,c,d = sorted((i,j,*T[k]))
    R = Counter(mul(p(a,b), p(c,d)))
    R.update(mul(p(a,d), p(b,c)))
    return {u[:k]+(u[k]-1,)+u[k+1:]: n for u,n in R.items()}

X, Y = p(1,9), p(3,6)
extras = {"16": p(1,6), "39": p(3,9)}
for arc in ((1,9),(3,6),(1,6),(3,9)):
    P = p(*arc)
    degree = sum((-1)**i for i in arc)//2
    assert all(sum(a*b for a,b in zip(u,h)) == degree for u in P)
    print("factor", arc, "distinct terms", len(P), "at all ones", sum(P.values()))
for D in ((1,6),(3,9)):
    assert not any(crosses(e,f) for e,f in [((1,9),(3,6)), ((1,9),D), ((3,6),D)])

cases = Counter()
stats = {j: Counter() for j in dirs}
closest = {}
first_failure = {}

def scan(P, a, b, name="-", c=0):
    cases[name,c] += 1
    tag = (a,b,name,c)
    assert sum(P.values()) == sum(X.values())**a * sum(Y.values())**b * (
        sum(extras[name].values())**c if c else 1)
    for j in dirs:
        lines = defaultdict(dict)
        for u,n in P.items():
            lines[u[:j]+u[j+1:]][u[j]] = n
        if tag == (2,1,"-",0) and j == 3:
            cal = lines[(-1,-1,1,0,-1,-1)]
            print("calibration", sorted(cal.items()))
            assert cal == {-2:2, -1:4, 0:2}
        s = stats[j]
        s["nonempty_slices"] += len(lines)
        for fixed,line in lines.items():
            if len(line) < 2:
                continue
            s["nonsingleton"] += 1
            lo,hi = min(line),max(line)
            v = [line.get(q,0) for q in range(lo,hi+1)]
            s["max_span"] = max(s["max_span"], hi-lo)
            s["gapped_slices"] += int(0 in v)
            for t in range(1,len(v)-1):
                left,mid,right = v[t-1:t+2]
                if left*right:
                    s["positive_flank_tests"] += 1
                    num,den = mid*mid,left*right
                    old = closest.get(j)
                    if old is None or num*old[1] < old[0]*den:
                        closest[j] = (num,den,tag,fixed,lo+t,(left,mid,right))
                    if num < den:
                        s["LC_violations"] += 1
                        first_failure.setdefault(("LC",j), (tag,fixed,lo,v,lo+t))
            for t in range(1,len(v)-1):
                L,R = max(v[:t]),max(v[t+1:])
                if v[t] < min(L,R):
                    i,k = v.index(L,0,t),v.index(R,t+1)
                    s["valley_slices"] += 1
                    first_failure.setdefault(("valley",j), (tag,fixed,lo,v,(lo+i,lo+t,lo+k)))
                    break

A = one
for a in range(1,6):
    A = mul(A,X)
    B = A
    for b in range(1,7-a):
        B = mul(B,Y)
        scan(B,a,b)
        for name,D in extras.items():
            C = B
            for c in range(1,min(2,6-a-b)+1):
                C = mul(C,D)
                scan(C,a,b,name,c)

assert sum(cases.values()) == 47
print("distinct cases by (D,c)", sorted(cases.items()))
for j in dirs:
    print("direction", T[j], dict(stats[j]))
    if j in closest:
        num,den,*witness = closest[j]
        print("minimum middle^2/(left*right)", Fraction(num,den),
              "at (a,b,D,c), fixed exponents, middle q, triple:", *witness)
print("first failures by property and direction:", first_failure)
```
