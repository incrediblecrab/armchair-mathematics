```python
from itertools import combinations, permutations, product
from collections import Counter
from math import gcd, comb
from time import monotonic

start = monotonic()
H = (0,0,1)
T = ((1,0,0),(0,1,0),(1,1,-1))

def norm(v):
    a,b,c = v
    d = gcd(gcd(a,b),c)
    assert d
    if (a or b or c)<0: d = -d
    return a//d,b//d,c//d

def cross(u,v):
    a,b,c=u; x,y,z=v
    return b*z-c*y,c*x-a*z,a*y-b*x

def dot(u,v):
    return u[0]*v[0]+u[1]*v[1]+u[2]*v[2]

def reps():
    box={norm(v) for v in product(range(-2,3),repeat=3) if v[:2]!=(0,0)}
    extra=sorted(box-set(T))
    seen=set()
    for e in combinations(extra,3):
        if e in seen: continue
        rs=T+e
        images=set()
        for u,v,w in combinations(rs,3):
            p,q,s=cross(u,v),cross(v,w),cross(w,u)
            if not (p[2] and q[2] and s[2] and dot(p,w)): continue
            other=tuple(r for r in rs if r not in (u,v,w))
            for o,x,y in permutations((p,q,s)):
                dx,dy,do=x[2],y[2],o[2]
                mapped=[]
                for r in other:
                    f=dot(r,o)
                    m=norm(((dot(r,x)*do-f*dx)*dy,(dot(r,y)*do-f*dy)*dx,f*dx*dy))
                    if m not in box: break
                    mapped.append(m)
                else: images.add(tuple(sorted(mapped)))
        assert e in images and images.isdisjoint(seen)
        seen.update(images)
        yield rs,len(images)
    assert len(seen)==comb(len(extra),3)

def crossings(rs):
    return sorted({norm(p) for r,s in combinations(rs,2) if (p:=cross(r,s))[2]})

def allowed(m,rs):
    return all(m[0]*r[1]!=m[1]*r[0] for r in rs)

def fixed(rs,ps,L,bmin=6):
    carriers=(H,)+rs
    cv=lambda m:sum(1<<j for j,p in enumerate(ps) if dot(m,p)==0)
    lc=cv(L)
    full=(1<<len(ps))-1
    assert lc and allowed(L,rs)
    other=set()
    for r in carriers:
        t=norm(cross(L,r))
        if t in ps: continue
        for j,q in enumerate(ps):
            if (lc>>j)&1: continue
            m=norm(cross(t,q))
            if allowed(m,rs): other.add(m)
    blue=[L]
    cover=[lc]
    for m in sorted(other):
        c=cv(m)
        if c&lc or (c.bit_count()>1 and m<L): continue
        blue.append(m); cover.append(c)
    n=len(blue)
    if n<bmin: return
    opts=[0]*len(ps)
    for i,c in enumerate(cover):
        while c:
            bit=c&-c; c-=bit
            opts[bit.bit_length()-1]|=1<<i
    if not all(opts): return
    adj=[0]*n
    for r in carriers:
        groups={}
        for i,m in enumerate(blue):
            t=norm(cross(m,r))
            groups[t]=groups.get(t,0)|(1<<i)
        for mask in groups.values():
            if mask&(mask-1):
                a=mask
                while a:
                    bit=a&-a; a-=bit
                    adj[bit.bit_length()-1]|=mask
    for i,c in enumerate(cover):
        while c:
            bit=c&-c; c-=bit
            adj[i]&=~opts[bit.bit_length()-1]
    def search(av,need,chosen):
        if len(chosen)+min(av.bit_count(),need.bit_count())<bmin: return
        if not need:
            yield tuple(blue[i] for i in chosen)
            return
        k=n+1; a=need
        while a:
            bit=a&-a; a-=bit
            v=opts[bit.bit_length()-1]&av
            if not v: return
            if v.bit_count()<k: best=v; k=v.bit_count()
        while best:
            bit=best&-best; best-=bit
            i=bit.bit_length()-1
            yield from search(av&adj[i],need^cover[i],chosen+(i,))
    yield from search(adj[0],full^lc,(0,))

grid=((1,0,0),(1,0,-1),(0,1,0),(0,1,-1))
assert list(fixed(grid,crossings(grid),(1,1,-1),1)) and any(
    set(sol)=={(1,1,0),(1,1,-1),(1,1,-2)}
    for sol in fixed(grid,crossings(grid),(1,1,-1),1))

hist=Counter()
near=None
best=-1
hits=0
nrep=ninput=nanchors=0
for idx,(rs,mult) in enumerate(reps()):
    nrep+=1
    ninput+=mult
    ps=crossings(rs)
    if len(ps)<6: continue
    aa={L for p,q in combinations(ps,2) if allowed(L:=norm(cross(p,q)),rs)}
    nanchors+=len(aa)
    for L in sorted(aa):
        for blue in fixed(rs,ps,L):
            assert L==min(aa.intersection(blue))
            assert all(sum(dot(p,m)==0 for m in blue)==1 for p in ps)
            assert all(allowed(m,rs) and any(dot(p,m)==0 for p in ps) for m in blue)
            unsafe=set()
            for u,v in combinations(blue,2):
                t=cross(u,v)
                if t[2]:
                    w=[i for i,r in enumerate(rs) if dot(r,t)==0]
                    assert len(w)==1
                    unsafe.update(w)
            k=len(unsafe)
            hist[len(blue),k]+=1
            if k>best:
                best=k
                near=(idx,rs,tuple(sorted(blue)),sorted(unsafe))
            if k==6:
                hits+=1
                if hits<=4: print("SURVIVOR",idx,rs,blue,flush=True)
    if (idx+1)%700==0:
        print("through",idx+1,"anchors",nanchors,"seconds",round(monotonic()-start,1),flush=True)
print("fixed branch: reps, input sets, anchors",nrep,ninput,nanchors)
print("exact completions by (blue size, unsafe reds)",sorted(hist.items()))
print("maximum",best,"first maximizer",near)
print("all-unsafe",hits,"seconds",round(monotonic()-start,1))
```
