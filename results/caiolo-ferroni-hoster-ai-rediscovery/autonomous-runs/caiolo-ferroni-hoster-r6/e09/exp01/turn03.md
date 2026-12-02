```python
from collections import Counter
from functools import cache, reduce
from fractions import Fraction as Q
from math import comb, gcd, floor
from time import monotonic
import numpy as np

start = monotonic()
T = (1, 11, 14, 15)
MASKS = (0, 1, 3, 7, 15, 23, 31, 63, 127, 255)

def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y-1) & x

def span_size(xs):
    a = {0}
    for x in xs:
        if x not in a:
            a.update([x^v for v in a])
    return len(a)

trank = [span_size(t for j,t in enumerate(T) if b>>j&1).bit_length()-1
         for b in range(16)]

@cache
def geometry(n):
    spaces = [(0,)]
    for bit in range(n):
        extra = []
        for P in spaces:
            seen = set()
            for a in range(1<<bit):
                if a in seen:
                    continue
                coset = tuple(a^v for v in P)
                seen.update(coset)
                extra.append(P + tuple((1<<bit)|v for v in coset))
        spaces.extend(extra)
    spaces.sort(key=len)
    bits = [sum(1<<v for v in P) for P in spaces]
    index = {x:i for i,x in enumerate(bits)}
    local = {j:[[v for v in range(1<<j) if not ((v&a).bit_count()&1)]
                for a in range(1,1<<j)] for j in range(1,n+1)}
    hyps = [tuple(index[sum(1<<P[v] for v in L)] for L in local[len(P).bit_length()-1])
            if len(P)>1 else () for P in spaces]
    return spaces,bits,hyps

raw_index, state_index = {}, {}
raw, states = [], []

@cache
def state(z,b):
    p,B,dense,ok,counts = raw[z]
    assert b in ok
    trans = Counter()
    for u,m in counts.items():
        pu,Bu,_,oku,_ = raw[u]
        C = b&Bu
        for b0 in subsets(C):
            if b0 not in oku:
                continue
            f = Counter()
            for extra in subsets(C^b0):
                f[pu-trank[b0|extra]] += (-1)**extra.bit_count()
            if any(f.values()):
                k = -1 if (u,b0)==(z,b) else state(u,b0)
                for e,v in f.items():
                    trans[k,e] += m*v
    sig = (p,dense,tuple(sorted((k,e,v) for (k,e),v in trans.items() if v)))
    if sig not in state_index:
        state_index[sig] = len(states)
        states.append(sig)
    return state_index[sig]

def add(n,mask):
    P,bits,hyps = geometry(n)
    thick = sum(1<<((u<<4)|s) for u in range(1<<(n-4))
                for s in (4,5,6,7,8,9,10) if s!=6 or mask>>u&1)
    ids = []
    for i,W in enumerate(P):
        p = len(W).bit_length()-1
        if not p:
            key = (0,)
        elif p==1:
            key = (1,bool(bits[i]&thick), W[1] if W[1] in T else 0)
        else:
            key = (p,tuple(sorted(ids[j] for j in hyps[i])))
        if key not in raw_index:
            z = raw_index[key] = len(raw)
            B = sum(1<<j for j,t in enumerate(T) if bits[i]>>t&1)
            A = [v for v in W if thick>>v&1]
            ok = {b for b in subsets(B)
                  if span_size(A+[t for j,t in enumerate(T) if b>>j&1])==len(W)}
            counts = Counter({z:1})
            for h,m in Counter(ids[j] for j in hyps[i]).items():
                for k,c in raw[h][4].items():
                    counts[k] += c*m
            for k in counts:
                if k!=z:
                    counts[k], rem = divmod(counts[k], (1<<(p-raw[k][0]))-1)
                    assert rem==0
            raw.append((p,B,bool(A),ok,counts))
        ids.append(raw_index[key])
    return state(ids[-1],15)

tops = {(7,m):add(7,m) for m in MASKS}
for n,m in [(4,0),(6,1),(5,1),(4,1)]:
    tops[n,m] = add(n,m)
targets = {(d,n,m):(d-n+4,k) for (n,m),k in tops.items() for d in (28,41)}
wanted = set(targets.values())
mh = max(h for h,k in wanted)

gauss = [[1]]
for h in range(1,mh+1):
    old = gauss[-1]
    gauss.append([1]+[old[i-1]+(old[i]<<i) for i in range(1,h)]+[1])

trans = []
for k,(p,dense,terms) in enumerate(states):
    rows = []
    for m in range(mh+1):
        weights = Counter()
        for j,e,c in terms:
            if j==-1:
                if not m:
                    continue
                j = k
            elif not m:
                assert j<k
            weights[j] += c << (e*m)
        assert all(w>=0 for w in weights.values())
        pairs = [(j,w) for j,w in weights.items() if w]
        rows.append((pairs,[(j,w) for j,w in pairs if states[j][1]]))
    trans.append(rows)

# A chain extends to a binary complete flag; absolute chain weights
# and choices of subchains contribute at most 2^(2r+1) per flag.
width = 1280
assert 45*46//2+2*45+2 < width-1
half = 1<<(width-1)
digit_mask = 2*half-1

def pack(cs):
    v = 0
    for c in reversed(cs):
        v = (v<<width)+c
    return v

def unpack(v,r):
    a = []
    for _ in range(r):
        c = ((v+half)&digit_mask)-half
        a.append(c)
        v = (v-c)>>width
    assert v==0
    return a

def gamma(H):
    n = len(H)-1
    rem = H[:]
    g = []
    for j in range(n//2+1):
        c = rem[j]
        g.append(c)
        for t in range(n-2*j+1):
            rem[j+t] -= c*comb(n-2*j,t)
    assert not any(rem)
    return tuple(g)

signed = []
answers = {}
for h in range(mh+1):
    row = [0]*len(states)
    signed.append(row)
    for k,(p,dense,_) in enumerate(states):
        r = h+p
        if r>45 or (h and not dense):
            continue
        if not r:
            row[k] = 1
            continue
        total = 0
        for i in range(h+1):
            src = signed[i]
            pairs = trans[k][h-i][int(i!=0)]
            total += gauss[h][i]*sum(w*src[j] for j,w in pairs)
        # F=K^{-1}, A=sum_{Y<X} (-1)^gap F_Y. Compute F K and F V.
        A = unpack(-total if r&1 else total,r)+[0,0]
        F, last = [], 0
        for j in range(r+1):
            last += A[r+1-j]-A[j]
            F.append(last)
        assert F==F[::-1] and min(F)>=0
        row[k] = (-1 if r&1 else 1)*pack(F)
        if (h,k) in wanted:
            H = [v+A[r-j] for j,v in enumerate(F)]
            assert H[-1]==0 and H[:-1]==H[-2::-1]
            answers[h,k] = gamma(H[:-1])
    if h%10==0:
        print("h",h,"seconds",round(monotonic()-start,1),flush=True)

G = {key:answers[val] for key,val in targets.items()}
for d in (28,41):
    for m,n,c in ((0,4,0),(3,6,1),(15,5,1),(255,4,1)):
        assert G[d,7,m]==G[d,n,c], (d,m,n,c)
    print("four exact control matches",d,"plane equals tetrahedron:",
          G[d,7,15]==G[d,7,23],flush=True)

def primitive(a):
    g = reduce(gcd,a,0)
    return [v//g for v in a] if g else []

def ev(P,p,q):
    # q^deg P * P(p/q), coefficients ascending
    v, den = P[-1], 1
    for c in reversed(P[:-1]):
        den *= q
        v = p*v+c*den
    return v

def sgn(v):
    return int(v>0)-int(v<0)

def sturm(P):
    S = [primitive(P),primitive([i*P[i] for i in range(1,len(P))])]
    while True:
        a,b = S[-2][:],S[-1]
        while len(a)>=len(b):
            shift = len(a)-len(b)
            t,L = a[-1]*sgn(b[-1]),abs(b[-1])
            a = [L*v for v in a]
            for i,v in enumerate(b):
                a[shift+i] -= t*v
            while a and not a[-1]:
                a.pop()
            a = primitive(a)
        if not a:
            break
        S.append([-v for v in a])
    def variations(xs):
        a = [sgn(v) for v in xs if v]
        return sum(x!=y for x,y in zip(a,a[1:]))
    v0,vi = variations([a[0] for a in S]),variations([a[-1] for a in S])
    return len(P)-1,len(P)-len(S[-1]),v0,vi

known = list(map(Q,["0","1/18","1/15","1/13","1/10","1/8","1/7","1/5",
                     "1/4","2/7","2/5","1/2","2/3","3/4","1","3/2","2",
                     "3","4","7","13","36"]))

def grid_bracket(P,l,u,D):
    a,b = floor(l*D),-floor(-u*D)
    vl,vr = sgn(ev(P,a,D)),sgn(ev(P,b,D))
    if not vl:
        return a,a
    if not vr:
        return b,b
    assert vl==-vr
    while b-a>1:
        m = (a+b)//2
        vm = sgn(ev(P,m,D))
        if vm==0:
            return m,m
        if vm==vl:
            a = m
        else:
            b = m
    return a,b

for d in (28,41):
    ps = {}
    for m in MASKS:
        g = G[d,7,m]
        assert len(g)-1==(d+3)//2 and min(g)>0
        ps[m] = primitive([(-1)**i*c for i,c in enumerate(g)])
    if d==41:
        nodes = known
    else:
        # Floating point only proposes common nodes; no count uses it.
        roots = [sorted(np.roots([c/max(map(abs,P)) for c in P[::-1]]).real)
                 for P in ps.values()]
        nodes = [Q(0)]
        for j in range(len(roots[0])-1):
            lo = max(a[j] for a in roots)
            hi = min(a[j+1] for a in roots)
            for q in range(1,1001):
                p = floor(lo*q)+1
                if lo < p/q < hi:
                    nodes.append(Q(p,q))
                    break
    print("d",d,"proposed nodes z, then +infinity:",",".join(map(str,nodes)),flush=True)
    for m,P in ps.items():
        signs = [sgn(ev(P,a.numerator,a.denominator)) for a in nodes]+[sgn(P[-1])]
        if signs==[(-1)**i for i in range(len(P))]:
            brackets = list(zip(nodes[:2],nodes[1:3]))
            cert = "alternation"
        else:
            deg,sf,v0,vi = sturm(P)
            print("separator miss",d,m,"(degree,sqfree,V0,Vinf)",(deg,sf,v0,vi),flush=True)
            if v0-vi<sf:
                print("FLAG RECOMPUTATION NEEDED",d,m,flush=True)
                continue
            import sympy as sp
            z = sp.Symbol("z")
            roots = sp.Poly.from_list(P[::-1],z).intervals(eps=sp.Rational(1,10**90))
            brackets = [(Q(str(l)),Q(str(u))) for (l,u),mult in roots[:2]]
            cert = "Sturm"
        D = 10**65
        bounds = [grid_bracket(P,l,u,D) if l!=u else (floor(l*D),-floor(-l*D))
                  for l,u in brackets]
        (a,b),(c,e) = bounds
        rl,ru = (10**12*c)//b,(10**12*e)//a
        assert rl==ru
        print("d mask cert floor(1e18*a1) floor(1e18*a2) floor(1e12*R1):",
              d,m,cert,a//10**47,c//10**47,rl,flush=True)
        if m in (15,23):
            print("half-shape brackets at denominator 10^65:",d,m,bounds,flush=True)
        if m==3:
            assert rl=={28:1179856550876,41:1089791136489}[d]
print("elapsed seconds",round(monotonic()-start,1))
```
