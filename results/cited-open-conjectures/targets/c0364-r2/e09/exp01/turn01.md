```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="ktt_hive8_"))
src = r'''
from itertools import product, combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import json

class Grid:
    def __init__(self,n):
        self.n=n
        self.P=[(a,b,n-a-b) for a in range(n+1) for b in range(n-a+1)]
        self.ix={p:i for i,p in enumerate(self.P)}
        self.intP=[p for p in self.P if min(p)>0]
        self.var={p:i+1 for i,p in enumerate(self.intP)}
        self.rows=[]
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            for p in self.P:
                if not p[j] or not p[k]: continue
                q=list(p); q[i]+=1; q[j]-=1
                r=list(p); r[i]+=1; r[k]-=1
                s=q.copy(); s[i]+=1; s[k]-=1
                self.rows.append(tuple(self.ix[tuple(t)] for t in (q,r,p,s)))
        self.maskrange=range(1<<(n-1))
        self.rev={m:int(f'{m:0{n-1}b}'[::-1],2) for m in self.maskrange}
        self.blocks={m:list(zip(z,z[1:])) for m in self.maskrange
                     for z in [[0]+[v for v in range(1,n) if m>>(v-1)&1]+[n]]}
        self.cod={m:sum((b-a)*(b-a-1)//2 for a,b in blocks)
                  for m,blocks in self.blocks.items()}
        self.flat={}
        self.joins={}
        for i,m in product(range(3),self.maskrange):
            pairs=[]
            for a,b in self.blocks[m]:
                for d in range(1,b-a):
                    for t in range(a,b-d):
                        p=[0]*3
                        p[i]=d; p[(i+1)%3]=t; p[(i+2)%3]=n-d-t
                        q=p.copy(); q[(i+1)%3]+=1; q[(i+2)%3]-=1
                        pairs.append((self.ix[tuple(p)],self.ix[tuple(q)]))
            self.flat[i,m]=pairs
            self.joins[i,m]=[(self.var.get(self.P[p],0),self.var.get(self.P[q],0)) for p,q in pairs]
    def canonical(self,a,b,c):
        x,y,z=self.rev[a],self.rev[b],self.rev[c]
        return min((a,b,c),(b,c,a),(c,a,b),(z,y,x),(y,x,z),(x,z,y))
    def reps(self,d):
        by=defaultdict(list)
        for c in self.maskrange: by[self.cod[c]].append(c)
        cod=len(self.intP)-d
        for a,b in product(self.maskrange,repeat=2):
            for c in by[cod-self.cod[a]-self.cod[b]]:
                if (a,b,c)==self.canonical(a,b,c): yield (a,b,c)
    def disp(self,pat):
        par=list(range(1+len(self.intP)))
        def root(p):
            while p!=par[p]:
                par[p]=par[par[p]]; p=par[p]
            return p
        for i,m in enumerate(pat):
            for p,q in self.joins[i,m]:
                x,y=root(p),root(q)
                if x!=y: par[max(x,y)]=min(x,y)
        groups=[root(self.var.get(p,0)) for p in self.P]
        mp={v:i for i,v in enumerate(sorted(set(groups)))}
        return tuple(mp[v] for v in groups)

def cross(u,v):
    return (u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def normals(g,ds):
    units=((0,0,0),(1,0,0),(0,1,0),(0,0,1))
    return tuple(tuple(x+y-z-w for x,y,z,w in zip(*(units[ds[t]] for t in row))) for row in g.rows)
@lru_cache(None)
def maxdet(forms):
    out=0
    for i,b in enumerate(forms):
        for a in forms[:i]:
            x,y,z=cross(a,b)
            for u,v,w in forms[i+1:]:
                out=max(out,abs(x*u+y*v+z*w))
    return out

def sieve(n):
    g=Grid(n); hist=Counter(); survivors=[]; sample={}
    for p in g.reps(3):
        ds=g.disp(p)
        if max(ds)!=3:
            hist['flat_dim',max(ds)]+=1
            continue
        rows=normals(g,ds)
        forms=tuple(sorted({max(a,tuple(-v for v in a)) for a in rows if any(a)}))
        h=maxdet(forms)
        hist['maxdet',h]+=1
        if h>1:
            survivors.append(p)
            sample.setdefault(h,(p,forms))
    return hist,survivors,sample
'''
(work/'grid.py').write_text(src)
exec(src)
for rank in (7,8):
    counts,survivors,sample=sieve(rank)
    (work/f'survivors{rank}.json').write_text(json.dumps(survivors))
    print("rank",rank,"sum C(block length,2) =", (rank-1)*(rank-2)//2-3,
          "D3 orbit counts",sorted(counts.items()),"survivors",len(survivors))
    print("examples by determinant",sample)
print("workspace",work)
```
