```python
from collections import Counter
from functools import cache
from itertools import groupby
from math import comb, prod
from fractions import Fraction
from time import monotonic

# A chain of flats can require marks in at most one original part:
# its nonempty zero sets lying in a single part are nested. Thus every
# flag count, and hence gamma, is additive in the deviations from full
# marking for the individual parts. Test this identity and use it to
# minimize each signed coefficient over ALL markings without listing them.
start = monotonic()
N = 17
bits = 4 + N*(2+(N+3*comb(N,2)).bit_length())
B = 1 << bits
stride = bits*((N-1)//2+1)
Z = 1 << stride
p = [1,1]
for j in range(2,N+1):
    p.append(p[-1]-B*p[-2])
weight = [(-1)**(j+1)*p[j] for j in range(N+1)]

def add(s,a):
    return tuple(sorted(s+(a,))) if a else s

@cache
def stir(n,k):
    if n==0:
        return int(k==0)
    if not 1<=k<=n:
        return 0
    return k*stir(n-1,k)+stir(n-1,k-1)

# Signed selection of monochromatic blocks, by #vertices and #blocks.
@cache
def bad(s):
    if not s:
        return ((0,0,1),)
    a = s[-1]
    out = Counter()
    for i,k,c in bad(s[:-1]):
        out[i,k] += c
        for h in range(1,a+1):
            b = c*comb(a,h)
            for j in range(1,h+1):
                out[i+h,k+j] += b*stir(h,j)*(-1)**j
    return tuple((i,k,c) for (i,k),c in out.items() if c)

@cache
def mixed(s):
    n = sum(s)
    out = [0]*(n//2+1)
    for h,k,c in bad(s):
        for j in range(k,min(n//2,k+n-h)+1):
            out[j] += c*stir(n-h,j-k)
    assert min(out)>=0
    return tuple((j,c) for j,c in enumerate(out) if c)

@cache
def splits(s):
    if not s:
        return (((),(),1),)
    n = s[-1]
    out = Counter()
    for r,t,c in splits(s[:-1]):
        for k in range(n+1):
            out[add(r,n-k),add(t,k)] += c*comb(n,k)
    return tuple((r,t,c) for (r,t),c in out.items())

# The exceptional part has 'rem' vertices in nonsingleton blocks.
# Its singleton survivors have not yet been adjoined to the result.
@cache
def merge(s,rem):
    out = Counter()
    for r,t,w in splits(s):
        for b,c in mixed(add(r,rem)):
            out[(1,)*b+t] += w*c
    return tuple(out.items())

@cache
def survivors(s):
    if not s:
        return (((),1),)
    n = s[-1]
    out = Counter()
    for t,c in survivors(s[:-1]):
        for k in range(n+1):
            out[add(t,k)] += c*comb(n,k)
    return tuple(out.items())

def state(s,a,u):
    return (add(s,a),0,0) if a==u else (s,a,u)

def accum(A,child,w,j):
    sh = j*stride
    for k in range(1,len(child)):
        if child[k]:
            A[k] += (w*child[k]) << sh

@cache
def default_zero(shape):
    n = sum(shape)
    A = [0]*(n+1)
    for t,c in survivors(shape):
        if t and t!=shape:
            accum(A,solve(t,0,0),c,n-sum(t))
    return tuple(A)

@cache
def solve(s,a,u):
    # All parts in s fully marked, one extra part of size a with u marks.
    assert (a==u==0 or a>u>=0 and s)
    n = sum(s)+a
    assert n
    D = [0]*(n+1)
    for k in range(a+1):
        for t,c in merge(s,a-k):
            if k==a and t==s:
                continue
            r = sum(t)+k
            assert 0<r<n
            for m in range(max(0,k-a+u),min(k,u)+1):
                child = solve(*state(t,k,m))
                D[r] += c*comb(u,m)*comb(a-u,k-m)*child[-1]
    A = list(default_zero(add(s,a)))
    # Correct the all-marked default when Z is supported on the
    # exceptional part: it must be chosen from that part's marks.
    for z in range(1,a+1):
        accum(A,solve(add(s,a-z),0,0),-comb(a,z),z)
        if z<=u:
            accum(A,solve(*state(s,a-z,u-z)),comb(u,z),z)
    h = ((-1)**(n+1)*p[n-1]) << (n*stride)
    h += sum(weight[n-k]*(D[k]+A[k]) for k in range(1,n))
    D[n] = h
    return tuple(D)

def unpack(v,base,sh,n):
    out = []
    for _ in range(n):
        a = v & (base-1)
        if a>=base//2:
            a -= base
        out.append(a)
        v = (v-a)>>sh
    assert not v
    return tuple(out)

@cache
def shiftweights(n,j):
    return tuple(comb(i,j) << (i-j) for i in range(j,n))

def shifted(s,a,u):
    n = sum(s)+a
    rev = unpack(solve(s,a,u)[-1],Z,stride,n+1)
    assert rev[0]==0
    raw = rev[:0:-1]
    return tuple(unpack(sum(v*w for v,w in zip(raw[j:],shiftweights(n,j))),
                        B,bits,(n-1)//2+1) for j in range(n))

def delta(A,B):
    return tuple(tuple(i-j for i,j in zip(u,v)) for u,v in zip(A,B))

def profile(s):
    full = shifted(s,0,0)
    parts = []
    for a,c in Counter(s).items():
        other = list(s)
        other.remove(a)
        dif = [delta(shifted(tuple(other),a,u),full) for u in range(a)]
        parts.append((a,c,dif))
    return full,parts

def combine(prof,marks):
    full,parts = prof
    R = [list(g) for g in full]
    for a,c,dif in parts:
        assert len(marks[a])==c
        for u in marks[a]:
            if u!=a:
                for g,h in zip(R,dif[u]):
                    for i,v in enumerate(h):
                        g[i] += v
    return R

W = combine(profile((2,3,4)),{2:[1],3:[2],4:[0]})
assert W[0]==[5281596,462699155,4155666401,5993665946,768382864]
assert W[-1]==[9488,638317,4537047,5178713,519178]
assert tuple(sum(g[i]*6**j for j,g in enumerate(W)) for i in range(5)) == (
    200705423238,14203612947179,106431536233193,128990852349566,13884628102912)
print("independently reconstructed mixed-mark rank-nine witness at q=2,8 and leading q row",flush=True)

def partitions(n,lo=1):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for s in partitions(n-i,i):
            yield (i,)+s

# v is the vector of weights for signed homogeneous evaluation at
# t=-num/den. It can also select the leading or constant coefficient.
def dot(g,v):
    return sum(a*b for a,b in zip(g,v))
def vec(d,f,sg):
    return tuple(sg*(-f.numerator)**i*f.denominator**(d-i) for i in range(d+1))

def worst(profs,v):
    best = None
    for full,parts in profs:
        for j,g in enumerate(full):
            val = dot(g,v)
            choice = []
            for a,c,dif in parts:
                m,row = 0,None
                for D in dif:
                    z = dot(D[j],v)
                    if z<m:
                        m,row = z,D[j]
                val += c*m
                if row is not None:
                    choice.append((c,row))
            if val<=0:
                witness = tuple(b+sum(c*h[k] for c,h in choice) for k,b in enumerate(g))
                assert dot(witness,v)==val
                return val,witness
            if best is None or val<best:
                best = val
    return best,None

grid = sorted({Fraction(j,8)*Fraction(2)**e for e in range(-23,11) for j in range(8,16)})

def certify(n,profs):
    d = (n-1)//2
    g = profs[0][0][0]
    runs = []
    for f in grid:
        y = dot(g,vec(d,f,1))
        if y:
            sign = 1 if y>0 else -1
            if not runs or runs[-1][0]!=sign:
                runs.append((sign,[]))
            runs[-1][1].append(f)
    if len(runs)!=d+1:
        print("reference node grid insufficient",n,flush=True)
        return
    ep = [worst(profs,v)[0] for v in [(1,)+(0,)*d,(0,)*d+(1,)]]
    print("rank",n,"endpoint minima (0, leading)",ep,flush=True)
    nodes = []
    for j in range(1,d):
        sign,band = runs[j]
        assert sign==(-1)**j
        while band:
            f = band[len(band)//2]
            mn,h = worst(profs,vec(d,f,sign))
            if h is None:
                nodes.append((str(-f),mn))
                break
            band = [a for a in band if dot(h,vec(d,a,sign))>0]
        if not band:
            print("no strict common grid node, not a root deficit",n,j,flush=True)
            return
    print("ALL-q cert",n,"strict",min(ep)>0,"internal nodes and signed minima",nodes,
          "seconds",round(monotonic()-start,1),flush=True)

for n in range(13,N+1):
    profs = []
    count = 0
    for s in partitions(n):
        if len(s)<2:
            continue
        if monotonic()-start>215:
            break
        profs.append(profile(s))
        count += prod(comb(a+c,c) for a,c in Counter(s).items())
    else:
        print("rank",n,"complete; unmarked shapes",len(profs),"marked shapes",count,
              "profile seconds",round(monotonic()-start,1),flush=True)
        certify(n,profs)
        continue
    print("stopped before full rank",n,"at",len(profs),"shapes; not certified",flush=True)
    break
```
