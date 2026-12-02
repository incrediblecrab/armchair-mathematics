```python
from pathlib import Path
from tempfile import mkdtemp
import sys, pickle
from collections import Counter

print("Possible supplied inputs:", sorted(p.name for p in Path.cwd().iterdir()
      if p.is_file() and (p.suffix.lower() in {".pkl",".gz",".json",".g6",".txt",".npz",".bz2",".xz",".dat"}
      or any(s in p.name.lower() for s in ("disk","hole","triang","corpus"))))[:100])
work = Path(mkdtemp(prefix="pathglue_"))
print("Experiment directory:", work, flush=True)
src = r'''
def tri(a,b,c):
    return min((a,b,c),(b,c,a),(c,a,b))

def links(F):
    S = [{} for _ in range(1+max(max(f) for f in F))]
    for a,b,c in F:
        S[a][b]=c
        S[b][c]=a
        S[c][a]=b
    R=[]
    for s in S:
        a=min(s)
        r=[a]
        while s[r[-1]] != a:
            r.append(s[r[-1]])
        assert len(r)==len(s)
        R.append(tuple(r))
    return R

def rooted(R, v):
    # The first directed edge and choice of rotation direction fix a map labeling.
    def code(w,sign):
        order=[v]
        parent=[w]
        num={v:0}
        out=[]
        for i,u in enumerate(order):
            r=R[u]
            j=r.index(parent[i])
            out.append(len(r))
            for k in range(len(r)):
                b=r[(j+sign*k)%len(r)]
                if b not in num:
                    num[b]=len(order)
                    order.append(b)
                    parent.append(u)
                out.append(num[b])
        return bytes(out)
    d=min(len(R[w]) for w in R[v])
    return min(code(w,s) for w in R[v] if len(R[w])==d for s in (1,-1))

def canon(R):
    inv=[(len(r),tuple(sorted(len(R[w]) for w in r))) for r in R]
    m=min(inv)
    return min(rooted(R,v) for v in range(len(R)) if inv[v]==m)

def generate(level):
    ans={}
    for F in level:
        R=links(F)
        x=len(R)
        for v,r in enumerate(R):
            d=len(r)
            for t in range(min(2,d-2)+1):
                # The inserted vertex may be chosen of minimum child degree.
                if d-t+1<t+3: continue
                for i in range(d):
                    strip=tuple(r[(i+j)%d] for j in range(t+2))
                    if t==0 and v!=min(v,*strip): continue
                    if t==1 and v>strip[1]: continue
                    if any(len(R[w])+(w in (strip[0],strip[-1]))<t+3
                           for w in range(x) if w!=v): continue
                    cut={tri(v,a,b) for a,b in zip(strip,strip[1:])}
                    assert cut<=F
                    H=(F-cut)|{tri(x,a,b) for a,b in zip(strip,strip[1:])}|{
                        tri(v,strip[0],x),tri(v,x,strip[-1])}
                    k=canon(links(H))
                    if k not in ans: ans[k]=H
    return list(ans.values())

def disks(level):
    out=[]
    for F in level:
        R=links(F)
        seen=set()
        for v,r in enumerate(R):
            if len(r)<4: continue
            k=rooted(R,v)
            if k in seen: continue
            seen.add(k)
            ren={a:i for i,a in enumerate((*r,*(u for u in range(len(R)) if u!=v and u not in r)))}
            faces=tuple(sorted(tri(*(ren[a] for a in f)) for f in F if v not in f))
            out.append((len(r),faces))
    return out

def adjacency(F):
    N=[set() for _ in range(1+max(max(f) for f in F))]
    for a,b,c in F:
        N[a].update((b,c)); N[b].update((a,c)); N[c].update((a,b))
    return N

def ports(h,N,k):
    for i in range(h):
        p=tuple((i+j)%h for j in range(k))
        if k<h and all(p[b] not in N[p[a]] for a in range(k) for b in range(a+2,k)):
            yield p
'''
(work/"maps.py").write_text(src)
sys.path.insert(0,str(work))
from maps import *
L=[frozenset(tri(*f) for f in [(0,1,2),(0,3,1),(0,2,3),(1,3,2)])]
D=[]
known={4:1,5:1,6:2,7:5,8:14,9:50,10:233}
for n in range(4,11):
    if n>4: L=generate(L)
    assert len(L)==known[n], (n,len(L))
    new=disks(L)
    D.extend(new)
    print("sphere order",n,"spheres",len(L),"new pointed disks by rim",dict(sorted(Counter(h for h,F in new).items())),flush=True)
with (work/"base.pkl").open("xb") as f: pickle.dump((L,D),f)
print("cumulative disks",len(D),"induced unoriented rim paths counted by vertex positions",
      {k:sum(len(list(ports(h,adjacency(F),k))) for h,F in D) for k in range(3,8)})
```
