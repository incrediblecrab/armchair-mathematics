```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import gcd

# Coordinates are the short and long simple-root evaluations, in that order.
I = (1, 0, 0, 1)
short = (-1, 0, 3, 1)
long = (1, 1, 0, -1)
theta = (1, 0, -3, -1)
roots = ((1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2))

def mul(A, B):
    a,b,c,d = A
    e,f,g,h = B
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

def act(A, x, y):
    a,b,c,d = A
    return a*x+b*y, c*x+d*y

def row(n, A):
    x,y = n
    a,b,c,d = A
    return x*a+y*c, x*b+y*d

G = [I]
for A in G:
    for s in (short, long):
        B = mul(A,s)
        if B not in G:
            G.append(B)
assert len(G) == 12
P = [[G.index(mul(A,B)) for B in G] for A in G]
inv = [p.index(0) for p in P]
rho = [act(A,1,1) for A in G]
f = [(int(x<0),int(y<0)) for x,y in rho]
states = list(product(range(12),repeat=2))
lin = [P[p][h] for p,h in states]

def length(g, x, y):
    u,v = rho[g]
    return sum(abs(a*x+b*y+(a*u+b*v)//12) for a,b in roots)

@cache
def affine(node):
    S,a,b = node
    p,h = states[S]
    x,y = act(G[p],a+f[h][0],b+f[h][1])
    return lin[S],x,y

L = [length(*affine((S,0,0))) for S in range(144)]
for S in range(144):
    assert length(*affine((S,2,3))) == L[S]+38

# For a finite reflection r, n is a primitive row annihilating im(r-I).
# Its coroot is primitive in Z^2, so (r,t) is an affine Weyl reflection
# exactly when n*t=0. For v*x^{-1}, n*r=n simplifies this to n*(t_v-t_x)=0.
norm = []
for a,b,c,d in G:
    if a*d-b*c == 1:
        norm.append(None)
    else:
        u,v = (a-1,c) if (a-1,c)!=(0,0) else (b,d-1)
        g = gcd(u,v)
        norm.append((v//g,-u//g))
normal = [[norm[P[v][inv[x]]] for x in range(12)] for v in range(12)]

def is_reflection_pair(v,x):
    vg,v1,v2 = affine(v)
    xg,x1,x2 = affine(x)
    n = normal[vg][xg]
    return n is not None and n[0]*(v1-x1)+n[1]*(v2-x2)==0

K = (1,3,5,7)
rules = {k:[[] for _ in states] for k in K}

# For a source (S,a,b) and target (T,a+i,b+j), length drop k fixes
# 10i+6j. Intersect the exact affine-reflection equation with each of
# the four sign regions for (i,j). No bound on a,b,i,j is assumed.
for S,(p,h) in enumerate(states):
    for T,(r,g) in enumerate(states):
        N = normal[lin[T]][lin[S]]
        if N is None:
            continue
        n1,n2 = row(N,G[r])
        m1,m2 = row(N,G[p])
        U,V = n1-m1,n2-m2
        if U<0 or V<0:
            n1,n2,m1,m2,U,V = -n1,-n2,-m1,-m2,-U,-V
        assert U>=0 and V>=0
        base = m1*f[h][0]+m2*f[h][1]-n1*f[g][0]-n2*f[g][1]
        for k in K:
            c = L[S]-L[T]-k
            if c%2:
                continue
            i0 = next(i for i in range(3) if (c-10*i)%6==0)
            j0 = (c-10*i0)//6
            # All solutions: (i,j)=(i0+3t,j0-5t).
            for ni,nj in product((0,1),repeat=2):
                A,B = U*ni-n1,V*nj-n2
                H,D = base+A*i0+B*j0,3*A-5*B
                cond = [
                    (-i0-1,-3) if ni else (i0,3),
                    (-j0-1,5) if nj else (j0,-5),
                    (H,D)
                ]
                if not (U or V):
                    cond.append((-H,-D))
                lo = hi = None
                for c0,c1 in cond:  # c0+c1*t >= 0
                    if c1>0:
                        l = -(c0//c1)
                        lo = l if lo is None else max(l,lo)
                    elif c1<0:
                        u = c0//(-c1)
                        hi = u if hi is None else min(u,hi)
                    elif c0<0:
                        break
                else:
                    assert lo is not None and hi is not None, (S,T,k,cond)
                    for t in range(lo,hi+1):
                        i,j = i0+3*t,j0-5*t
                        a0,b0 = max(0,-i),max(0,-j)
                        rhs = H+D*t
                        # U*(a-a0)+V*(b-b0)=rhs in the nonnegative quadrant.
                        def put(a,fa,b,fb):
                            rules[k][S].append((T,i,j,a,fa,b,fb))
                        if U and V:
                            for da in range(rhs//U+1):
                                rem = rhs-U*da
                                if rem%V==0:
                                    put(a0+da,True,b0+rem//V,True)
                        elif U:
                            if rhs%U==0:
                                put(a0+rhs//U,True,b0,False)
                        elif V:
                            if rhs%V==0:
                                put(a0,False,b0+rhs//V,True)
                        else:
                            assert rhs==0
                            put(a0,False,b0,False)

print("drop rule boxes:", {k:sum(map(len,rules[k])) for k in K}, flush=True)

# a coordinate guard is either the singleton l or the entire tail [l,infty).
# On a source tail the translated target must stay in one remaining-depth
# class. These caps preserve every drop path and its state/offset sequence.
caps = [[(0,0)]*144]
for d in range(1,8):
    C = []
    for S in range(144):
        A=B=0
        for k in K:
            if k>d:
                continue
            for T,i,j,a,fa,b,fb in rules[k][S]:
                ta,tb = caps[d-k][T]
                A=max(A,a+1 if fa else max(a,ta-i))
                B=max(B,b+1 if fb else max(b,tb-j))
        C.append((A,B))
    assert all(a>=u and b>=v for (a,b),(u,v) in zip(C,caps[-1]))
    caps.append(C)
print("regions by depth:", [sum((a+1)*(b+1) for a,b in C) for C in caps], flush=True)

@cache
def down(v,k):
    S,a,b = v
    return tuple((T,a+i,b+j) for T,i,j,l,fl,m,fm in rules[k][S]
                 if (a==l if fl else a>=l) and (b==m if fm else b>=m))

def regions(d):
    for S,(A,B) in enumerate(caps[d]):
        for a,b in product(range(A+1),range(B+1)):
            yield S,a,b

def top6(w):
    levels = [{} for _ in range(7)]
    levels[0][w] = []
    witness = {}
    marked = set()
    zeros = 0
    for d,level in enumerate(levels):
        for v,up in level.items():
            q = len(up)-d
            assert q>=0
            if q:
                witness[v]=v
            else:
                z=next((witness[u] for u in up if u in witness),None)
                if z is not None:
                    witness[v]=z
                if d==6:
                    zeros+=1
                    if z is not None:
                        marked.add(v)
            for k in K:
                if d+k>6:
                    break
                dest=levels[d+k]
                for x in down(v,k):
                    dest.setdefault(x,[]).append(v)
    return levels,witness,marked,zeros

def multiplicity40(w):
    S,a,b=w
    A,B=caps[6][S]
    upper=(40-L[S])//10
    total=0
    for i in (range(a,upper+1) if a==A else (a,)):
        jmax=(40-L[S]-10*i)//6
        total+=max(0,jmax-b+1) if b==B else int(b<=jmax)
    return total

old = {}
six = Counter()
small = Counter()
h6 = Counter()
h40 = Counter()
for w in regions(6):
    levels,wit,marked,zeros=top6(w)
    m=multiplicity40(w)
    stats=dict(tops=1,pairs=len(levels[6]),zeros=zeros,marked=len(marked))
    six.update(stats)
    small.update({key:m*val for key,val in stats.items()})
    if marked:
        old[w]=marked
        for y in marked:
            det=sum(wit.get(v)==v for v in levels[6][y])
            h6[det]+=1
            if m:
                h40[det]+=m
print("regenerated corank six:",dict(six),"detectors",dict(sorted(h6.items())),flush=True)
print("length <=40:",dict(small),"detectors",dict(sorted(h40.items())),flush=True)

simple = ((G.index(theta),0,1),(G.index(long),0,0),(G.index(short),0,0))
def word(v):
    g,x,y=affine(v)
    l=length(g,x,y)
    rev=[]
    while l:
        for i,(h,a,b) in enumerate(simple):
            u,vv=act(G[g],a,b)
            nxt=P[g][h],x+u,y+vv
            if length(*nxt)==l-1:
                g,x,y=nxt
                rev.append(str(i))
                l-=1
                break
        else:
            raise AssertionError((g,x,y))
    assert (g,x,y)==(0,0,0)
    return ''.join(reversed(rev)) or 'e'

unique_hist=Counter()
inc_hist=Counter()
detector_levels=Counter()
summary=Counter()
variants=defaultdict(set)
candidate=None
for w in regions(7):
    S,a,b=w
    A,B=caps[6][S]
    parent=S,min(a,A),min(b,B)
    if parent not in old:
        continue
    levels,wit,marked,_=top6(w)
    da,db=a-parent[1],b-parent[2]
    assert marked=={(s,i+da,j+db) for s,i,j in old[parent]}
    summary['refined marked top regions']+=1
    summary['refined marked y']+=len(marked)
    marked_by_x=defaultdict(list)
    for y in marked:
        for x in down(y,1):
            marked_by_x[x].append(y)
    summary['distinct filtered x']+=len(marked_by_x)
    summary['marked cover incidences']+=sum(map(len,marked_by_x.values()))
    sig={y:[] for y in marked}
    for x,ys in marked_by_x.items():
        # Direct v*x^{-1} test on EVERY point in all four layers of I_w.
        star=[(d,v) for d in (6,4,2,0) for v in levels[d] if is_reflection_pair(v,x)]
        via_rules={(d,v) for d in (6,4,2,0) for v in levels[d] if x in down(v,7-d)}
        assert set(star)==via_rules and all((6,y) in via_rules for y in ys)
        assert len(star)>=7
        positive=[(d,v) for d,v in star if len(levels[d][v])>d]
        if len(star)==7:
            n=len(positive)
            unique_hist[n]+=1
            inc_hist[n]+=len(ys)
            detector_levels[tuple(sum(e==d for e,v in positive) for d in (6,4,2,0))]+=1
            if n==0 and candidate is None:
                z=wit[ys[0]]
                zd=next(d for d in range(7) if z in levels[d])
                Wlen=length(*affine(w))
                candidate=dict(generators="0 affine, 1 long, 2 short; m01=3,m12=6,m02=2",
                               w=word(w),L=Wlen,x=word(x),degree_x=Wlen,z=word(z),
                               degree_z=Wlen+len(levels[zd][z])-zd,
                               star=[(word(v),Wlen+len(levels[d][v])-d) for d,v in star])
        # Normalize full stars by the top parameters to check whether the
        # marked-point computations themselves actually change inside a parent.
        signature=(x[0],x[1]-a,x[2]-b,tuple(sorted(
            (d,v[0],v[1]-a,v[2]-b,len(levels[d][v])-d) for d,v in star)))
        for y in ys:
            sig[y].append(signature)
    for y in marked:
        variants[parent,(y[0],y[1]-da,y[2]-db)].add(tuple(sorted(sig[y])))

assert len(variants)==six['marked']
local_hist=Counter()
for patterns in variants.values():
    for pattern in patterns:
        for _,_,_,star in pattern:
            if len(star)==7:
                local_hist[sum(q>0 for d,s,i,j,q in star)]+=1
print("corank-seven refinement:",dict(summary))
print("detectors per distinct zero (region,x):",sorted(unique_hist.items()))
print("detectors per zero (region,y,x) incidence:",sorted(inc_hist.items()))
print("positive-neighbor coranks (6,4,2,0), distinct starts:",sorted(detector_levels.items()))
print("distinct full-star patterns per original marked class:",
      sorted(Counter(map(len,variants.values())).items()))
print("zero incidences counting each distinct pattern once per original marked class:",
      sorted(local_hist.items()))
print("candidate:",candidate)
```
