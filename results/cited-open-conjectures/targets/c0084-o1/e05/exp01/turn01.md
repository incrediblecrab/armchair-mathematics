```python
from collections import Counter
from functools import cache
from hashlib import sha256
from math import gcd

# Coordinates are evaluations on the short and long simple roots.
I = (1, 0, 0, 1)
S = ((-1, 0, 3, 1), (1, 1, 0, -1))
roots = ((1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2))
K = (1, 3, 5)

def mv(g, u):
    a, b, c, d = g
    x, y = u
    return a*x+b*y, c*x+d*y

def mul(g, h):
    a,b,c,d = g
    e,f,i,j = h
    return a*e+b*i, a*f+b*j, c*e+d*i, c*f+d*j

def inv(g):
    a,b,c,d = g
    det = a*d-b*c
    assert abs(det) == 1
    return det*d, -det*b, -det*c, det*a

def row(u, g):
    x,y = u
    a,b,c,d = g
    return x*a+y*c, x*b+y*d

G = [I]
for g in G:
    for s in S:
        h = mul(g, s)
        if h not in G:
            G.append(h)
assert len(G) == 12

# An affine isometry with finite part r is a reflection iff r is one
# of these six reflections and its translation is on the coroot line.
normal = {}
for g in G:
    for s, coroot in zip(S, ((2,-3), (-1,2))):
        x,y = mv(g, coroot)
        assert gcd(x,y) == 1 and max(abs(x),abs(y)) <= 3
        normal[mul(mul(g,s),inv(g))] = (y,-x)
assert len(normal) == 6

# State (p,h), parameters a,b>=0: w = p t_{(a,b)+shift(h)} h.
# For the interior point c=(1,1)/12, w(c) is strictly in chamber p.
# Thus every affine element has exactly one such parametrization.
P, V, shift, L = [], [], [], []
for p in G:
    for h in G:
        u,v = mv(h,(1,1))
        assert 0 < abs(u) < 12 and 0 < abs(v) < 12
        f = (int(u<0), int(v<0))
        X,Y = mv(p,(12*f[0]+u,12*f[1]+v))
        assert all((i*X+j*Y)%12 for i,j in roots)
        L.append(sum(abs((i*X+j*Y)//12) for i,j in roots))
        P.append(p)
        V.append(mul(p,h))
        shift.append(f)
# Length at a,b is L[state] + 10a + 6b: all six absolute-value
# signs in the alcove hyperplane count are fixed in chamber p.
N = len(L)

# Split A*x+B*y=D in the nonnegative quadrant into disjoint boxes.
# A box coordinate is either a singleton or an integer tail (hi=-1).
def boxes(A,B,D):
    assert A*B >= 0, (A,B)
    if A < 0 or B < 0:
        A,B,D = -A,-B,-D
    if D < 0:
        return
    if A == B == 0:
        if D == 0:
            yield 0,-1,0,-1
    elif B == 0:
        if D%A == 0:
            yield D//A,D//A,0,-1
    elif A == 0:
        if D%B == 0:
            yield 0,-1,D//B,D//B
    else:
        for x in range(D//A+1):
            t = D-A*x
            if t%B == 0:
                yield x,x,t//B,t//B

rules = {(s,k): [] for s in range(N) for k in K}
for s in range(N):
    for t in range(N):
        eta = normal.get(mul(V[t],inv(V[s])))
        if eta is None:
            continue
        u,v = row(eta,P[s])
        U,VV = row(eta,P[t])
        A,B = U-u,VV-v
        F,H = shift[s],shift[t]
        for k in K:
            # |N(mu')-N(mu)|<=12+k. On either side of the mirror
            # the nonzero slopes of N along the coroot have magnitude
            # >=2. Thus mu' is within floor((12+k)/2) coroot steps
            # of mu or its finite reflection. Folding this segment to
            # dominant coordinates changes either coordinate by at most
            # 3 per step; removing the shifts costs at most one more.
            bound = 3*((12+k)//2)+1
            for i in range(-bound,bound+1):
                d = L[s]-L[t]-k-10*i
                if d%6 or abs(d//6)>bound:
                    continue
                j = d//6
                lo,bo = max(0,-i),max(0,-j)
                C = U*(i+H[0])+VV*(j+H[1])-u*F[0]-v*F[1]
                for x,X,y,Y in boxes(A,B,-C-A*lo-B*bo):
                    rules[s,k].append((lo+x,-1 if X<0 else lo+X,
                                       bo+y,-1 if Y<0 else bo+Y,t,i,j))
for R in rules.values():
    R.sort()
    assert len(set(R)) == len(R)

# cap[r,s] certifies coordinate saturation for the complete remaining
# r-rank computation. On an unbounded guard, propagate the target cap
# backwards by the offset. Above a singleton, that rule is inactive.
cap = [[(0,0) for s in range(N)] for r in range(7)]
for r in range(1,7):
    for s in range(N):
        ca = cb = 0
        for k in K:
            if k > r:
                break
            for a,A,b,B,t,i,j in rules[s,k]:
                ta,tb = cap[r-k][t]
                ca = max(ca, A+1 if A>=0 else max(a,ta-i))
                cb = max(cb, B+1 if B>=0 else max(b,tb-j))
        cap[r][s] = ca,cb

print("rule boxes by drop:", [sum(len(rules[s,k]) for s in range(N)) for k in K])
print("max caps and number of regions at each depth:",
      [(max(a for a,b in c), max(b for a,b in c),sum((a+1)*(b+1) for a,b in c)) for c in cap])
print("depth-six cap multiplicities:", sorted(Counter(cap[6]).items()))
print("rules/caps SHA256:", sha256(repr((sorted(rules.items()),cap)).encode()).hexdigest(), flush=True)

@cache
def down(key,k):
    s,a,b = key
    out = tuple((t,a+i,b+j) for l,h,m,n,t,i,j in rules[s,k]
                if a>=l and (h<0 or a<=h) and b>=m and (n<0 or b<=n))
    assert len(set(out)) == len(out)
    return out

def inspect(top):
    layers = [{} for _ in range(7)]
    # For each vertex: upward degree, positive upward degree,
    # flags (1=incoming cover, 2=positive strictly above via covers).
    layers[0][top] = [0,0,0]
    result = Counter(tops=1)
    for r,layer in enumerate(layers):
        for y,(deg,det,flags) in layer.items():
            q = deg-r
            assert q>=0 and (not r or flags&1), (top,r,y,deg,flags)
            if r==6:
                result["starts"] += 1
                if q==0:
                    result["zero"] += 1
                    if flags&2:
                        result["needs"] += 1
                        result["detectors_"+str(det)] += 1
                        if not det:
                            above = {y}
                            star, pos = [], []
                            for h in range(5,-1,-1):
                                for z,(u,_,_) in layers[h].items():
                                    if any(c in above for c in down(z,1)):
                                        above.add(z)
                                        if u>h:
                                            pos.append((z,h,u-h))
                                    if 6-h in K and y in down(z,6-h):
                                        star.append((z,h,u-h))
                            print("FAIL: finite matrices in indexing order", G)
                            print("top,start; positive above; entire upward star (state,a,b),corank,q:",
                                  top,y,pos,star,flush=True)
                            raise SystemExit
                continue
            for k in K:
                if r+k>6:
                    break
                dest = layers[r+k]
                tag = (1 | (2 if q or flags&2 else 0)) if k==1 else 0
                for z in down(y,k):
                    val = dest.get(z)
                    if val is None:
                        dest[z] = [1,int(q>0),tag]
                    else:
                        val[0] += 1
                        val[1] += q>0
                        val[2] |= tag
    return result

total,small = Counter(),Counter()
for s in range(N):
    A,B = cap[6][s]
    for a in range(max(A,(40-L[s])//10)+1):
        for b in range(max(B,(40-L[s]-10*a)//6)+1):
            symbolic = a<=A and b<=B
            bounded = L[s]+10*a+6*b<=40
            if symbolic or bounded:
                counts = inspect((s,a,b))
                if symbolic:
                    total.update(counts)
                if bounded:
                    small.update(counts)
print("length <= 40 cross-check:",sorted(small.items()))
print("ALL depth-six regions (each tail counted once):",sorted(total.items()))
```
