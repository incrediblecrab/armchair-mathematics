```python
import itertools, functools, math, time
from collections import Counter, defaultdict
import numpy as np
import sympy as sp

S, B = 1 << 38, 1 << 40
U = dict(enumerate((377499929,188745572,94372121,47185961,23592966,
                    11796481,5898241,2702160,1208443,540432,241689,
                    108087,48338,21618),21))
expected = (0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,
            32973,87811,235381,634847,1721159)
x = sp.Symbol("x")
eps = sp.Rational(1,1 << 86)

# The complete list of splits left by the smaller-limb calculation in turn 3.
splits = {n: ([(n//2,n//2+1)] if n%2 else
              [(n//2-1,n//2+1),(n//2,n//2)]) for n in U}
wanted = defaultdict(set)
for n, pairs in splits.items():
    for h,j in pairs:
        wanted[h].add(n)
        wanted[j].add(n)

def coeff(f):
    a = []
    while f:
        m = f & (B-1)
        a.append(-m if len(a)&1 else m)
        f >>= 40
    return a

def ev(c,p):
    y,v = p*p,c[0]
    for j in range(1,len(c)):
        v = v*y + (c[j] << (76*j))
    return v

@functools.cache
def rad(f):
    c = coeff(f)
    if len(c)==1: return 0,0
    z = -c[1] if len(c)==2 else max(np.roots(c).real)
    mid = round(S*math.sqrt(z))
    for pad in (2,16,256,4096,65536):
        a,b = max(0,mid-pad),mid+pad
        if ev(c,a)>0 or ev(c,b)<0: continue
        dc = c
        while len(dc)>1:
            deg = len(dc)-1
            dc = [t*(deg-i) for i,t in enumerate(dc[:-1])]
            if ev(dc,b)<=0: break
        else:
            return a,b
    (a,b),_ = sp.Poly.from_list(c,gens=x).intervals(eps=sp.Rational(1,S*S))[-1]
    return int(sp.floor(S*sp.sqrt(a))),int(sp.ceiling(S*sp.sqrt(b)))

@functools.cache
def poly(f,h):
    return sp.Poly.from_dict({(h-2*j,):v for j,v in enumerate(coeff(f))},x,domain=sp.ZZ)

@functools.cache
def top(f,h):
    ans = []
    for I,m in reversed(poly(f,h).intervals(eps=eps)):
        ans.extend([I]*m)
        if len(ans)>=2: return ans[:2]
    raise ArithmeticError((f,h))

def cmp_root(f,h,i,g,j,k):
    a,b = top(f,h)[i]
    c,d = top(g,j)[k]
    if b<c: return -1
    if d<a: return 1
    p,q = poly(f,h),poly(g,j)
    l,u = min(a,c),max(b,d)
    assert p.count_roots(l,u)==q.count_roots(l,u)==1
    assert sp.gcd(p,q).count_roots(l,u)==1, ("refine",f,h,i,g,j,k)
    return 0

def gap(f,h):
    (a,b),(c,d) = top(f,h)
    return a-d,b-c

def join(f,d,g,e):
    return f*g+B*d*e

def comet(n,k):
    star = 1+k*B
    f,d = star,1
    for _ in range(n-2*k-2):
        f,d = f+B*d,f
    return join(f,d,star,1)

best = {}
for n in U:
    comp = [(*gap(comet(n,k),n),k) for k in range((n-2)//2+1)]
    a,b,k = min(comp,key=lambda row:row[1])
    assert all(b<c for c,d,j in comp if k!=j)
    assert sp.ceiling(S*b)==U[n]
    best[n] = (a,b,k)

pool = {}
def rooted(h):
    if h==1:
        yield (1,1,2)
        return
    def rec(left,smin,imin,f,d,w):
        for s in itertools.chain(range(smin,left//2+1),(left,)):
            start = imin if s==smin else 0
            rows = pool[s]
            for i in range(start,len(rows)):
                g,e,u = rows[i]
                F,D,W = join(f,d,g,e),d*g,(w<<(2*s))|u
                if s==left:
                    yield F,D,W<<1
                else:
                    yield from rec(left-s,s,i,F,D,W)
    yield from rec(h-1,1,0,1,1,1)

kept = defaultdict(list)
def test(h,f,d,w):
    if not wanted[h]: return
    a,b = rad(f)
    ext = f+B*d
    umax = U[min(wanted[h])]
    if ev(coeff(ext),b+umax)<0: return
    c,e = rad(ext)
    for n in wanted[h]:
        if c-b>=U[n]: continue
        if e-a>=U[n]:
            i,j = top(ext,h+1)[0]
            l,m = top(f,h)[0]
            if S*(i-m)>=U[n]: continue
            assert S*(j-l)<U[n]
        kept[n,h].append((f,d,w,a,b))

# Stream the unary-rooted order-18 trees while visiting order 17.
# All other order-18 rooted trees have largest child order <=16.
unary = 0
for h in range(1,19):
    start = time.monotonic()
    rows = []
    count = 0
    for f,d,w in rooted(h):
        count += 1
        if h<=16: rows.append((f,d,w))
        test(h,f,d,w)
        if h==17:
            test(18,f+B*d,f,(1<<35)|(w<<1))
            unary += 1
    pool[h] = rows
    total = count+(unary if h==18 else 0)
    assert total==expected[h], (h,total,expected[h])
    if wanted[h]:
        print("order",h,"enumerated",total,"leaf survivors (n,count)",
              [(n,len(kept[n,h])) for n in sorted(wanted[h])],
              "seconds",round(time.monotonic()-start,1),flush=True)

def edges(w):
    stack,es = [],[]
    v = 0
    for ch in bin(w)[2:]:
        if ch=="1":
            if stack: es.append((stack[-1],v))
            stack.append(v)
            v += 1
        else:
            stack.pop()
    assert not stack
    return v,es

def is_comet(w,z,n,k):
    import networkx as nx
    h,A = edges(w)
    j,C = edges(z)
    assert h+j==n
    G = nx.Graph(A+[(u+h,v+h) for u,v in C]+[(0,h)])
    l = n-2*k
    H = nx.path_graph(l)
    H.add_edges_from((0,l+i) for i in range(k))
    H.add_edges_from((l-1,l+k+i) for i in range(k))
    return nx.is_isomorphic(G,H)

stats = Counter()
centred = []
wins = []
for n in U:
    ca,cb,k = best[n]
    for h,j in splits[n]:
        A,C = kept[n,h],kept[n,j]
        pairs = itertools.combinations(A,2) if h==j else itertools.product(A,C)
        counts = Counter()
        for (f,d,w,a,b),(g,e,z,c,t) in pairs:
            if max(a-t,c-b)>=U[n]: continue
            if b>=c and t>=a and cmp_root(f,h,0,g,j,0)==0:
                counts["equal-radius"] += 1
                continue
            if max(b-c,t-a)>=U[n]:
                al,au = top(f,h)[0]
                cl,cu = top(g,j)[0]
                if S*max(al-cu,cl-au)>=U[n]: continue
                assert S*max(au-cl,cu-al)<U[n]
            F = join(f,d,g,e)
            lo,hi = gap(F,n)
            center = cmp_root(f,h,0,F,n,1)>0 and cmp_root(g,j,0,F,n,1)>0
            label = "center" if center else "off"
            if lo>cb:
                label += "/loss"
                if center: centred.append((lo/cb,hi/ca,n,h,j,w,z,F))
            elif hi<ca:
                label += "/win"
                wins.append((n,h,j,w,z,F,lo,hi,ca,cb))
            else:
                assert F==comet(n,k) and is_comet(w,z,n,k), ("unresolved",n,h,j,w,z)
                label += "/comet-tie"
            counts[label] += 1
        stats.update(counts)
        print("split",n,h,j,dict(counts),flush=True)

print("TOTAL",dict(stats),"strict wins",len(wins))
for r in wins: print("WIN",r)
if centred:
    L,V,n,h,j,w,z,F = min(centred,key=lambda r:r[1])
    rival = [r[0] for r in centred if (r[2],r[7])!=(n,F)]
    print("closest among centered distinct-radius post-filter joins",
          "n,h,j,words",n,h,j,w,z,"unique gap leader",not rival or V<min(rival),
          "ratio times 10^6",sp.floor(10**6*L),sp.ceiling(10**6*V))
    ca,cb,k = best[n]
    for name,I in (("T",gap(F,n)),("comet", (ca,cb))):
        print(name,"2^72 gap enclosure",sp.floor(I[0]*2**72),sp.ceiling(I[1]*2**72))
    print("root=0; preorder-labelled limb edge lists",edges(w),edges(z))
```
