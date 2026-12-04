```python
from pathlib import Path
src = r'''
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import json

v,x,y,r = 6,7,8,9
def verts(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(it):
    return sum(1<<i for i in it)
def edge(g,i,j):
    g[i]|=1<<j
    g[j]|=1<<i
def extend(g,s):
    return tuple(a|(((s>>i)&1)<<len(g)) for i,a in enumerate(g))+(s,)
def path6(g):
    def dfs(i,left,d):
        if d==6: return True
        return any(dfs(j,left&~g[i],d+1) for j in verts(g[i]&left))
    return any(dfs(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))
@lru_cache(None)
def coord(n,j):
    w=1<<j
    return ((1<<w)-1)*(((1<<(1<<n))-1)//((1<<(2*w))-1))<<w
@lru_cache(maxsize=60000)
def cube(n,s,t):
    b=(1<<(1<<n))-1
    for i in verts(s):
        b &= coord(n,i) if t>>i&1 else ~coord(n,i)
    return b
def domain(g):
    # All one-vertex extensions that create no induced P6.
    n=len(g)
    ok=(1<<(1<<n))-1
    for I in combinations(range(n),5):
        S=mask(I)
        ds=[(g[i]&S).bit_count() for i in I]
        if max(ds)>2 or sum(ds) not in (6,8): continue
        comps=[]
        unseen=S
        while unseen:
            front=unseen&-unseen
            C=0
            while front:
                C|=front
                nxt=0
                for j in verts(front): nxt|=g[j]
                front=nxt&S&~C
            unseen &= ~C
            comps.append(tuple(i for i in verts(C) if (g[i]&C).bit_count()<2))
        if len(comps)>2 or any(not c for c in comps): continue
        for ends in product(*comps): ok &= ~cube(n,S,mask(ends))
    return ok
def side(m):
    E=list(combinations(range(m),2))
    ans=[]
    seen=set()
    for b in range(1<<len(E)):
        g=[0]*m
        for j,(a,c) in enumerate(E):
            if b>>j&1: edge(g,a,c)
        for t in range(1<<m):
            if t.bit_count()<2 or any(not (t&~(g[i]|1<<i)) for i in verts(t)): continue
            key=(tuple(g),t)
            if key in seen: continue
            aut=[]
            for perm in permutations(range(m)):
                h=[0]*m
                for i in range(m): h[perm[i]]=mask(perm[j] for j in verts(g[i]))
                kk=(tuple(h),mask(perm[j] for j in verts(t)))
                seen.add(kk)
                if kk==key: aut.append(perm)
            ans.append((g,t,aut))
    return ans
def roots(m):
    l=6-m
    U=side(m); V=U if m==l else side(l)
    for h,(a,t,au) in enumerate(U):
        for k,(b,w,bu) in enumerate(V):
            if m==l and k<h: continue
            transforms=[]
            for f,e in product(au,bu):
                transforms.append([1<<(f[i]*l+e[j]) for i in range(m) for j in range(l)])
                if m==l and h==k:
                    transforms.append([1<<(e[j]*l+f[i]) for i in range(m) for j in range(l)])
            seen=set()
            for cross in range(1<<(m*l)):
                if cross in seen: continue
                bits=list(verts(cross))
                seen.update(sum(tr[i] for i in bits) for tr in transforms)
                g=[0]*10
                for i in range(m): g[i]=a[i]
                for j in range(l): g[m+j]=b[j]<<m
                for d in bits: edge(g,d//l,m+d%l)
                for i in range(6): edge(g,i,x if i<m else y)
                for i in verts(t|(w<<m)): edge(g,r,i)
                edge(g,v,x); edge(g,v,y)
                yield tuple(g)
def covers(g):
    # Each touching exclusive sees the entire neutral component of r:
    # otherwise y-v-x-p-u-u' or its mirror is an induced P6.
    touch=g[r]&63
    return [(p,q) for p in verts(g[x]|1<<x) for q in verts(g[y]|1<<y)
            if ((1<<p)|(1<<q))&touch and
            not touch&~(g[p]|g[q]|1<<p|1<<q)]
def requirements(n,ok,p,q):
    avoid=(1<<p)|(1<<q)
    zyes=(1<<x)|(1<<y)|(1<<r)
    eyes=(1<<v)|(1<<r)
    def typed(yes,no):
        return 0 if yes&no else ok&cube(n,yes|no,yes)
    return (typed(zyes,avoid|1<<v),typed(eyes,avoid|1<<x),typed(eyes,avoid|1<<y))
'''
Path('guard6_experiment.py').write_text(src)
from guard6_experiment import *
out={}
for m in (4,3):
    cnt=Counter()
    hist=Counter()
    kept=[]
    for g in roots(m):
        cnt['eligible_orbits']+=1
        if path6(g): continue
        cnt['P6_free']+=1
        pairs=covers(g)
        hist[len(pairs)]+=1
        if not pairs:
            cnt['no_certified_cover']+=1
            kept.append(g)
            continue
        ok=domain(g)
        if all(all(requirements(10,ok,p,q)) for p,q in pairs):
            cnt['separate_domains_nonempty_for_every_pair']+=1
            kept.append(g)
        else:
            cnt['eliminated_even_before_joint_realization']+=1
    out[m]=kept
    print((m,6-m),dict(cnt),'cover-pair histogram',sorted(hist.items()),flush=True)
Path('guard6_roots.json').write_text(json.dumps(out))
```
