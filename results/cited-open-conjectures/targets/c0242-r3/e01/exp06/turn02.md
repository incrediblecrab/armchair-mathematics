```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb
from fractions import Fraction
from time import monotonic
import sympy as sp
from sympy.polys.euclidtools import dup_resultant

# Eliminate the offset as well as the dimension for narrow supports.
# y=m-a, d=2a+e+1.  On the admissible cone:
# P_{e+2}(m)=(2m+e)^2 P_e(m)-4y(y+d+w-1) P_e(m-1).
# Thus P_e and its backward difference in y must have a common root.
start = monotonic()
def spaces(s, r):
    for piv in combinations(range(s), r):
        free = [j for j in range(s) if j not in piv]
        choices = []
        for p in piv:
            row = [1 << p]
            for j in free:
                if j < p:
                    row += [h | (1 << j) for h in row]
            choices.append(row)
        for basis in product(*choices):
            yield basis, free

def span(rows):
    out = [0]
    for h in rows:
        out += [i ^ h for i in out]
    return out

cases = defaultdict(set)
for s in range(2, 7):
    for (h,k), _ in spaces(s,2):
        K = tuple(i for i in range(1 << s)
                  if not ((i&h).bit_count()%2 or (i&k).bit_count()%2))
        if K[-1] <= 15:
            for e in (0,1):
                cases[K,e].add(("binary",s))
for s in range(3, 7):
    for basis, free in spaces(s,3):
        V = span(basis)
        for t in span([1 << j for j in free]):
            A = [v ^ t for v in V]
            S = tuple(sorted(max(A)-d for d in A))
            if S[-1] <= 15:
                cases[S,0].add(("flat",s))

def lin(v,c):
    return [v[0]*c] + [x+c*y for x,y in zip(v,v[1:])] + [v[-1]]

def coeffs(S,a,e):
    w = S[-1]
    d = 2*a+e+1
    R = [(-1)**w * (d-1+2*w)**e]
    D = [1]
    for i in reversed(range(w)):
        D = lin(D,d+i)
        R = lin(R,-i)
        if i in S:
            c = (-1)**i * (d-1+2*i)**e
            R = [x+c*z for x,z in zip(R,D)]
    while len(R)>1 and not R[-1]:
        R.pop()
    return R

@lru_cache(None)
def diffweights(d):
    return [[(-1)**(j-k+1)*comb(j,k) for j in range(k+1,d+1)] for k in range(d)]

def backdiff(p):
    return [sum(x*z for x,z in zip(p[k+1:],row))
            for k,row in enumerate(diffweights(len(p)-1))]

def tail(f):
    return (f[0]>0 and min(f)>=0) or (f[0]<0 and max(f)<=0)

def moments(S,e,a,m):
    r = Fraction(1)
    out = [Fraction(0) for _ in range(2*len(S)+2)]
    for i in range(S[-1]+1):
        if i in S:
            for j in range(e,len(out),2):
                out[j] += 2*(-1)**i*r*(2*a+2*i+e)**j
        if i<S[-1]:
            r *= Fraction(m-a-i,m+a+e+1+i)
    return out

Y = sp.Symbol("y")
def analyze(S,e):
    w = S[-1]
    if not any(i%2 for i in S):
        return "one sign", 0, 0, 0
    if e==0 and min(sum((-1)**i for i in S[:k]) for k in range(1,len(S)+1))>=0:
        # Positive summation by parts because binomial weights strictly decrease.
        return "positive prefix sums", 0, 0, 0
    T = w+e
    early = [coeffs(S,a,e) for a in range(1,T+2)]
    d = max(map(len,early))-1   # each coefficient in a has degree <= T
    if d==0:
        return "independent of y", 0, 0, 0   # P(0)>0
    bound = (2*d-1)*T-d*d
    def res(a):
        p = early[a-1] if a<=len(early) else coeffs(S,a,e)
        if len(p)<d+1:
            return 0  # common projective root at infinity in fixed degrees
        q = backdiff(p)
        return int(dup_resultant([sp.ZZ(z) for z in reversed(p)],
                                 [sp.ZZ(z) for z in reversed(q)],sp.ZZ))
    vals = [res(a) for a in range(1,bound+3)]
    deltas = []
    while vals:
        deltas.append(vals[0])
        vals = [v-u for u,v in zip(vals,vals[1:])]
    assert deltas.pop()==0
    while deltas and not deltas[-1]:
        deltas.pop()
    if not deltas:
        return "identically zero resultant", 0, 0, 0
    a = 1
    exceptional = 0
    while not tail(deltas):
        if deltas[0]==0:
            exceptional += 1
            p = sp.Poly.from_list(coeffs(S,a,e)[::-1],Y,domain=sp.ZZ)
            g = p.gcd(p-p.shift(-1))
            for r in g.ground_roots():
                if r.is_Integer and int(r)>=w:
                    m = a+int(r)
                    if 2*m+e>8192:
                        M = moments(S,e,a,m)
                        deficit = next(j for j,v in enumerate(M) if v)
                        assert deficit>=4
                        print("HIT (before flat alignment check):",S,e,a,m,
                              "n",2*m+e,"deficit",deficit,"first nonzero normalized moment",
                              str(M[deficit]),"template tags",cases[S,e],flush=True)
        for i in range(len(deltas)-1):
            deltas[i] += deltas[i+1]
        a += 1
        if a>4096:
            return "tail not certified", len(deltas)-1,a,exceptional
    # R(a+t)=sum Delta^i R(a) binom(t,i); hence no integer zeros for t>=0.
    return "nonzero resultant tail", len(deltas)-1,a,exceptional

summary=Counter()
widths=defaultdict(Counter)
max_degree=max_base=exceptions=0
ordered=sorted(cases,key=lambda se:(se[0][-1],se[1],se[0]))
print("distinct narrow (S,e) planned:",len(ordered),flush=True)
for j,(S,e) in enumerate(ordered):
    if monotonic()-start>235:
        print("time cutoff at index",j,"next case",S,e,flush=True)
        break
    status,degree,base,exceptional = analyze(S,e)
    summary[status]+=1
    widths[S[-1]][status]+=1
    max_degree=max(max_degree,degree)
    max_base=max(max_base,base)
    exceptions+=exceptional
    if status in ("identically zero resultant","tail not certified"):
        print("UNRESOLVED",S,e,status,flush=True)
print("completed",sum(summary.values()),"summary",dict(summary))
for w,c in sorted(widths.items()):
    print("w",w,dict(c))
print("max resultant degree, max certified tail base, exceptional positive offsets:",
      max_degree,max_base,exceptions)
```
