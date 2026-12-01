```python
from math import comb, factorial, prod
from fractions import Fraction
from itertools import accumulate
from collections import Counter

N = 100
S = [[0]*(N+1) for _ in range(N+1)]
S[0][0] = 1
C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]
for b in range(1,N+1):
    for c in range(1,b+1):
        S[b][c] = c*S[b-1][c]+S[b-1][c-1]

def gamma(h):
    n = len(h)-1
    assert h == h[::-1]
    g = []
    for j in range(n//2+1):
        g.append(h[j]-sum(v*C[n-2*i][j-i] for i,v in enumerate(g)))
    return g

# Independent large-m limit: the dual augmented polynomial of the
# partition lattice on b coordinates, not its unaugmented polynomial.
partition = [None,[1]]
limit = {}
for b in range(2,N+1):
    a = [0]*(b+1)
    for c in range(1,b):
        gap = b-c
        w = (-1)**(gap+1)*S[b][c]
        for j,h in enumerate(partition[c]):
            a[j] += w*h
            a[j+gap+1] -= w*h
    h = list(accumulate(a))[:-1]
    partition.append(h)
    limit[b] = gamma(h)

samples = {r:[] for r in range(7,N+1)}
def evaluate(m):
    H,D,W = [[1]],[[0]],[1]
    powers = [m**j for j in range(N+1)]
    for b in range(1,N+1):
        W = [(W[c-1] if c else 0)+((1+c*m)*W[c] if c<b else 0)
             for c in range(b+1)]
        h,delta = [0]*(b+2),[0]*(b+2)
        for c in range(b):
            gap = b-c
            sign = 1 if gap%2 else -1
            w = sign*W[c]
            lost = sign*S[b-1][c]*powers[gap-1]
            passed = sign*S[b-1][c-1]*powers[gap] if c else 0
            for j,(hc,dc) in enumerate(zip(H[c],D[c])):
                v = w*hc
                e = lost*hc+passed*dc
                h[j] += v
                h[j+gap+1] -= v
                delta[j] += e
                delta[j+gap+1] -= e
        h = list(accumulate(h))[:b+1]
        h[b] += (-1)**b
        assert h.pop() == 0
        delta = list(accumulate(delta))[:b+1] if b>1 else [0]
        if b>1:
            assert delta.pop() == 0
        H.append(h)
        D.append(delta)
        if b>=7 and m<=b+2:
            pair = (gamma([v-b*e for v,e in zip(h,delta)]),gamma(h))
            mu = prod(1+j*m for j in range(b-1))
            assert pair[0][0] == mu*(b-1)*(m-1)
            assert pair[1][0] == mu*(1+(b-1)*m)
            samples[b].append(pair)

for m in range(2,N+3):
    evaluate(m)
print("endpoint evaluations complete through rank",N,flush=True)

fall = [[1]]
for j in range(N):
    p = fall[-1]
    fall.append([a-j*b for a,b in zip([0]+p,p+[0])])
fac = [factorial(i) for i in range(N+1)]

def interpolate(vals):
    v,out = list(vals),[0]*len(vals)
    for j in range(len(out)):
        a,rem = divmod(v[0],fac[j])
        assert rem == 0
        for i,s in enumerate(fall[j]):
            out[i] += a*s
        v = [b-a for a,b in zip(v,v[1:])]
    return out

def at_integer(p,x):
    v = 0
    for a in reversed(p):
        v = v*x+a
    return v

def at_neg_dyadic(p,a,s):
    # Evaluate at -a/2^s, multiplied by (2^s)^deg.
    v,shift = p[-1],0
    for i in range(len(p)-2,-1,-1):
        shift += s
        v = (p[i]<<shift)-a*v
    return v

def search(r,cols,sub):
    d = (r-1)//2
    assert all(p[0]>0 and p[-1]>0 for p in cols)
    ref = cols[0]
    groups = [(1,[])]
    for e in range(-2*r,13):
        for j in range(sub):
            n = (sub+j)<<max(e,0)
            s = (sub.bit_length()-1)+max(-e,0)
            trim = min((n & -n).bit_length()-1,s)
            n,s = n>>trim,s-trim
            v = at_neg_dyadic(ref,n,s)
            if not v:
                continue
            sign = 1 if v>0 else -1
            if groups[-1][0]!=sign:
                groups.append((sign,[]))
            groups[-1][1].append((n,s))
    if len(groups)!=d+1:
        return None
    cuts = []
    for sign,points in groups[1:-1]:
        mid = len(points)//2
        for i in sorted(range(len(points)),key=lambda i:abs(i-mid)):
            n,s = points[i]
            if all(sign*at_neg_dyadic(p,n,s)>0 for p in cols):
                cuts.append(Fraction(-n,1<<s))
                break
        else:
            return None
    return cuts

stats = Counter()
failed = []
for r in range(7,N+1):
    rows = samples.pop(r)
    cols = []
    for end in (0,1):
        A = [interpolate(v) for v in zip(*(pair[end] for pair in rows[:r]))]
        assert [at_integer(p,r) for p in A] == rows[-1][end]
        assert [p[-1] for p in A] == limit[r]
        cols.extend(zip(*A))
    for sub in (8,32,128):
        cuts = search(r,cols,sub)
        if cuts is not None:
            stats[sub] += r+1
            if r in (40,50,60,70,80,90,100):
                print("r",r,"cuts",len(cuts),"nearest/farthest from 0",
                      str(cuts[0]),str(cuts[-1]),"grid",sub,flush=True)
            break
    else:
        failed.append(r)
        print("No joint grid certificate for r",r,flush=True)
print("certified (r,k) families by grid resolution:",dict(stats),
      "ranks unresolved:",failed,
      "leading m coefficient equals augmented partition-lattice polynomial in all ranks 7..100")
```
