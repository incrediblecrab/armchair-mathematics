```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from operator import mul, sub

def scale(p, m):
    return tuple(m*x for x in p)

@cache
def parts(n, k, top):
    if n == 0:
        return ((),) if k == 0 else ()
    return tuple((x,)+p for x in range(min(k,top),-1,-1)
                 for p in parts(n-1,k-x,x))

@cache
def kostka(s,w):
    # GT interlacing, fixing the sum on each level by the weight.
    assert sum(s) == sum(w)
    if len(s) == 3:
        t = w[0]+w[1]
        lo = max(s[1],t-s[1],w[0],w[1])
        hi = min(s[0],t-s[2])
        return max(0,hi-lo+1)
    assert len(s) == 4
    t = sum(w[:3])
    return sum(kostka((i,j,t-i-j),w[:3])
               for i in range(s[1],s[0]+1)
               for j in range(max(s[2],t-i-s[2]),min(s[1],t-i-s[3])+1))

@cache
def alt(a):
    t = tuple(v+len(a)-1-i for i,v in enumerate(a))
    return [(p,(-1)**sum(x<y for i,x in enumerate(p) for y in p[i+1:]))
            for p in permutations(t)]

@cache
def lr(a,b,z):
    if any(t<max(x,y) for t,x,y in zip(z,a,b)) or sum(a)+sum(b)!=sum(z):
        return 0
    zz = tuple(v+len(z)-1-i for i,v in enumerate(z))
    total = 0
    for p,sgn in alt(a):
        w = tuple(map(sub,zz,p))
        if min(w)>=0 and max(w)<=b[0]:
            total += sgn*kostka(b,tuple(sorted(w,reverse=True)))
    assert total>=0
    return total

@cache
def skew(rules):
    word,used,hist = [],[0]*4,Counter()
    def visit(i):
        if i==len(rules):
            hist[tuple(used)] += 1
            return
        right,above = rules[i]
        for j in range(0 if above<0 else word[above]+1,
                       4 if right<0 else word[right]+1):
            if j and used[j]>=used[j-1]:
                continue
            word.append(j)
            used[j] += 1
            visit(i+1)
            used[j] -= 1
            word.pop()
    visit(0)
    return tuple(hist.items())

@cache
def comps(n,k):
    if n==1:
        return ((k,),)
    return tuple((i,)+t for i in range(k+1) for t in comps(n-1,k-i))

@cache
def removals(c,k):
    out = []
    for e in comps(len(c),k):
        eta = tuple(map(sub,c,e))
        if eta[-1]<0 or any(i<j for i,j in zip(eta,eta[1:])):
            continue
        pos,rules = {},[]
        for i,(l,r) in enumerate(zip(eta,c)):
            for j in range(r,l,-1):
                rules.append((pos.get((i,j+1),-1),pos.get((i-1,j),-1)))
                pos[i,j] = len(rules)-1
        out.append((eta,skew(tuple(rules))))
    return out

@cache
def norm(p,dual):
    return (tuple(p[0]-x for x in reversed(p)) if dual
            else tuple(x-p[-1] for x in p))

@cache
def chan(key,d,m):
    p,q,r = key
    det,rem = divmod(sum(map(sum,key))+d,len(p))
    assert not rem
    c = tuple(m*(det-x) for x in reversed(r))
    h = Counter()
    if c[-1]>=0:
        a,b = scale(q,m),scale(p,m)
        for eta,terms in removals(c,d*m):
            f = lr(a,b,eta)
            if f:
                for rho,v in terms:
                    h[rho] += f*v
    return tuple(h[t] for t in parts(4,d*m,d*m))

def catalog(n,d,upper):
    shapes = [p[::-1] for p in combinations_with_replacement(range(5),n)]
    size = defaultdict(list)
    for p in shapes:
        size[sum(p)].append(p)
    g = {}
    for x,y in product(shapes,repeat=2):
        for z in size[sum(x)+sum(y)+(-d if upper else d)]:
            k = tuple(sorted((norm(x,upper),norm(y,upper),norm(z,not upper)),
                             key=lambda p:(sum(p),p)))
            rep = (x,y,z)
            if k not in g:
                g[k] = [0,rep]
            g[k][0] += 1
            old = g[k][1]
            if (max(x[0],y[0],z[0]),sum(z),rep)<(max(p[0] for p in old),sum(old[2]),old):
                g[k][1] = rep
    return g

def assemble(ur,vr,d):
    t = d+max(x[0] for x in vr)
    return tuple(tuple((1+(i==2))*t+x for x in p)+q for i,(p,q) in enumerate(zip(ur,vr)))

def dot(u,v):
    return sum(map(mul,u,v))

def direct(a,b,z):
    # Count the actual full LR arrays, without a block formula or characters.
    n = len(z)
    @cache
    def row(i,used,prev):
        if i==n:
            return int(used==b)
        k,s = i+1,z[i]-a[i]
        cap = [b[j]-used[j] for j in range(k)]
        for j in range(1,k):
            cap[j] = min(cap[j],used[j-1]-used[j])
        suf = [0]*(k+1)
        for j in reversed(range(k)):
            suf[j] = cap[j]+suf[j+1]
        if not 0<=s<=suf[0]:
            return 0
        x = [0]*n
        def fill(j,left,above):
            if j==k:
                return int(left==0) and row(i+1,tuple(u+v for u,v in zip(used,x)),tuple(x))
            hi = min(left,cap[j])
            if i:
                hi = min(hi,a[i-1]-a[i]+above-(s-left))
            ans = 0
            for v in range(max(0,left-suf[j+1]),hi+1):
                x[j] = v
                ans += fill(j+1,left-v,above+prev[j])
            return ans
        return fill(0,s,0)
    ans = row(0,(0,)*n,(0,)*n)
    row.cache_clear()
    return ans

totals, support, controls = Counter(),Counter(),{}
for d in (1,2):
    tables = {(s,n):catalog(n,d,s) for s,n in product((False,True),(3,4))}
    initial = {s:{chan(k,d,1) for n in (3,4) for k in tables[s,n]} for s in (False,True)}
    hits = {(u,v) for u in initial[True] for v in initial[False] if dot(u,v)==3}
    g = {}
    for (s,n),tab in tables.items():
        useful = {u if s else v for u,v in hits}
        groups = {}
        for k,(cnt,rep) in tab.items():
            first = chan(k,d,1)
            if first not in useful:
                continue
            sig = (first,chan(k,d,2),chan(k,d,4))
            if sig not in groups:
                groups[sig] = [0,rep,k]
            groups[sig][0] += cnt
            old = groups[sig][1]
            if (max(p[0] for p in rep),sum(rep[2]),rep)<(max(p[0] for p in old),sum(old[2]),old):
                groups[sig][1:] = [rep,k]
        g[s,n] = groups
    for n,l in product((3,4),repeat=2):
        hist = Counter()
        for u,(uc,ur,uk) in g[True,n].items():
            for v,(vc,vr,vk) in g[False,l].items():
                if (u[0],v[0]) not in hits:
                    continue
                prod1,prod2,prod4 = (tuple(map(mul,x,y)) for x,y in zip(u,v))
                h2,h4 = sum(prod2),sum(prod4)
                weight = uc*vc
                hist[h2,h4] += weight
                totals[d,h2,h4] += weight
                k1,k4 = sum(bool(x) for x in prod1),sum(bool(x) for x in prod4)
                support[d,h2,k1,k4] += weight
                if k1<2 and k4<2 and (h2,h4) in ((5,9),(6,15)):
                    continue
                triple = assemble(ur,vr,d)
                tag = d,h2,h4
                score = (-k1,-k4,sum(triple[2]),len(triple[2]),triple)
                if tag not in controls or score<controls[tag][0]:
                    controls[tag] = (score,triple,uk,vk)
        print("delta, block lengths, ordered counts by (H2,H4):",
              d,n,l,dict(sorted(hist.items())),flush=True)

print("totals",sorted(totals.items()))
print("ordered counts by (delta,H2,active channels at 1,active channels at 4):",
      sorted(support.items()),flush=True)
for (d,h2,h4),(_,triple,uk,vk) in sorted(controls.items()):
    print("control",d,triple,flush=True)
    for m in (1,2,3,4):
        u,v = chan(uk,d,m),chan(vk,d,m)
        terms = [(tuple(x for x in rho if x),i,j) for rho,i,j in
                 zip(parts(4,m*d,m*d),u,v) if i*j]
        h = direct(*(scale(p,m) for p in triple))
        print("M, nonzero (rho,U,V), direct LR:",m,terms,h,flush=True)
        assert h==dot(u,v)
```
