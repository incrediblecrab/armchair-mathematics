```python
from pathlib import Path
import tempfile, shutil, itertools, math, collections, time, sys

work = Path(tempfile.mkdtemp(prefix="sixred-"))
src = r'''
from itertools import product, combinations, permutations
from collections import Counter
from math import gcd

H = (0,0,1)
TRI = ((1,0,0),(0,1,0),(1,1,-1))
def norm(v):
    a,b,c = v
    d = gcd(gcd(a,b),c)
    if not d: raise ValueError("zero projective vector")
    if (a or b or c)<0: d = -d
    return (a//d,b//d,c//d)
def cross(u,v):
    a,b,c=u; x,y,z=v
    return (b*z-c*y,c*x-a*z,a*y-b*x)
def dot(u,v):
    return u[0]*v[0]+u[1]*v[1]+u[2]*v[2]
def pts(rs):
    return tuple(sorted({norm(p) for r,s in combinations(rs,2) if (p:=cross(r,s))[2]}))
def orbits():
    box={norm(v) for v in product(range(-2,3),repeat=3) if v[:2]!=(0,0)}
    extras=sorted(box-set(TRI))
    seen=set()
    out=[]
    for extra in combinations(extras,3):
        if extra in seen: continue
        rs=TRI+extra
        images=set()
        for u,v,w in combinations(rs,3):
            p,q,s=cross(u,v),cross(v,w),cross(w,u)
            if not (p[2] and q[2] and s[2] and dot(p,w)): continue
            others=tuple(r for r in rs if r not in (u,v,w))
            for o,x,y in permutations((p,q,s)):
                dx=x[2]; dy=y[2]; do=o[2]
                mapped=[]
                for r in others:
                    fo=dot(r,o)
                    f=norm(((dot(r,x)*do-fo*dx)*dy,
                            (dot(r,y)*do-fo*dy)*dx,fo*dx*dy))
                    if f not in box: break
                    mapped.append(f)
                else:
                    images.add(tuple(sorted(mapped)))
        assert extra in images and not images.intersection(seen)
        seen.update(images)
        out.append((rs,len(images)))
    assert len(seen)==len(list(combinations(extras,3)))
    return out

def allowed(l,rs):
    return all(l[0]*r[1]!=l[1]*r[0] for r in rs)
def anchors(rs,ps):
    return sorted({l for p,q in combinations(ps,2) if allowed(l:=norm(cross(p,q)),rs)})
def fixed(rs,ps,L,bmin=6,unsafe=True):
    # L is selected. Every other blue has an uncovered witness Q and must
    # pass through L's intersection with a red or with infinity.
    cover=lambda l:sum(1<<j for j,p in enumerate(ps) if dot(p,l)==0)
    lc=cover(L)
    assert lc and allowed(L,rs)
    carriers=(H,)+tuple(rs)
    rest=((1<<len(ps))-1)^lc
    lines=set()
    for r in carriers:
        t=cross(L,r)
        if any(not dot(L,p) and cross(t,p)==(0,0,0) for p in ps): continue
        for j,q in enumerate(ps):
            if (rest>>j)&1:
                m=norm(cross(q,t))
                if allowed(m,rs): lines.add(m)
    blue=[L]+sorted(lines)
    cv=[cover(m) for m in blue]
    valid=[j for j in range(1,len(cv)) if not cv[j]&lc]
    blue=[L]+[blue[j] for j in valid]
    cv=[lc]+[cv[j] for j in valid]
    n=len(blue)
    if n<bmin: return
    opts=[0]*len(ps)
    for i,c in enumerate(cv):
        for j in range(len(ps)):
            if c>>j&1: opts[j]|=1<<i
    if any(not v for v in opts): return
    adj=[0]*n
    witness=[[0]*n for _ in range(n)]
    allred=(1<<len(rs))-1
    possible=0
    for i,j in combinations(range(n),2):
        if cv[i]&cv[j]: continue
        t=cross(blue[i],blue[j])
        w=0
        if t[2]:
            for k,r in enumerate(rs):
                if not dot(t,r):
                    w=1<<k
                    break
            if not w: continue
        possible|=w
        adj[i]|=1<<j; adj[j]|=1<<i
        witness[i][j]=witness[j][i]=w
    if unsafe and possible!=allred: return
    def dfs(av,need,chosen,w):
        if len(chosen)+min(av.bit_count(),need.bit_count())<bmin: return
        if not need:
            if not unsafe or w==allred:
                yield tuple(blue[i] for i in chosen)
            return
        t=need; best=None; bestn=n+1
        while t:
            bit=t&-t;t-=bit
            opts_here=opts[bit.bit_length()-1]&av
            count=opts_here.bit_count()
            if not count: return
            if count<bestn: best,bestn=opts_here,count
        while best:
            bit=best&-best;best-=bit
            i=bit.bit_length()-1
            wi=w
            for j in chosen: wi|=witness[i][j]
            yield from dfs(av&adj[i],need^cv[i],chosen+(i,),wi)
    yield from dfs(adj[0],rest,(0,),0)
'''
(work/"red.py").write_text(src)
sys.path.insert(0,str(work))
import red
start=time.monotonic()
rows=red.orbits()
import json
(work/"rows.json").write_text(json.dumps(rows))
print("workspace",work,"c++",shutil.which("g++"),"classes",len(rows),"labeled input sets",sum(n for _,n in rows))
print("classes by number of finite red crossings",sorted(collections.Counter(len(red.pts(r)) for r,n in rows).items()))
grid=((1,0,0),(1,0,-1),(0,1,0),(0,1,-1))
sol=list(red.fixed(grid,red.pts(grid),(1,1,-1),bmin=1,unsafe=False))
assert any(set(s)=={(1,1,0),(1,1,-1),(1,1,-2)} for s in sol)
print("grid control completions",len(sol),"preprocessing seconds",round(time.monotonic()-start,1))
start=time.monotonic(); na=nr=0
for idx,(r,n) in enumerate(rows[:100]):
    ps=red.pts(r)
    for L in red.anchors(r,ps):
        na+=1
        for blue in red.fixed(r,ps,L):
            print("multiple-crossing-line survivor",idx,r,blue,flush=True)
            nr+=1
            if nr>=3: break
        if nr>=3: break
    if nr>=3: break
print("fixed-anchor pilot",idx+1,"classes",na,"anchors",nr,"hits",round(time.monotonic()-start,2),"seconds")
```
