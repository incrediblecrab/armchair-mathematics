```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="fourblock-"))
src = r'''
from itertools import product, combinations_with_replacement, permutations
from collections import Counter
from time import monotonic
from functools import reduce
from operator import and_, or_
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def grids():
    parents = [c for c in combinations_with_replacement(range(1,7),4) if sum(c)==15]
    cases = {tuple(sorted(v)) for c in parents for v in product(*(range(a,-1,-2) for a in c))}
    return parents, sorted(cases,key=lambda c:(sum(c),c))

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def chains(a,b):
    return [ [(x,j) for x in range(a-j+1)]+[(a-j,y) for y in range(j+1,b+1)]
             for j in range(min(a,b)+1)]

class Grid:
    def __init__(self,c):
        self.c=c
        D=self.D=(sum(c)-3)//2
        pts=self.pts=list(product(*(range(a+1) for a in c)))
        self.ind={p:i for i,p in enumerate(pts)}
        N=len(pts)
        self.full=(1<<N)-1
        self.r=sum(sum(p)==D for p in pts)
        self.w=sum(sum(p)==D+1 for p in pts)
        self.log=Counter()
        if self.r==self.w: return
        intervals=[{(l,h):sum(1<<i for i,f in enumerate(pts) if l<=f[j]<=h)
                    for l in range(a+1) for h in range(l,a+1)} for j,a in enumerate(c)]
        def box(l,h):
            return reduce(and_,(I[x,y] for I,x,y in zip(intervals,l,h)))
        self.comp=[]
        self.up=[]
        rows=[];cols=[]
        for i,p in enumerate(pts):
            up=box(p,c)^(1<<i)
            self.up.append(up)
            self.comp.append(up|box((0,0,0,0),p))
            idx=list(bits(up))
            rows.extend([i]*len(idx));cols.extend(idx)
        self.mat=csr_matrix((np.ones(len(rows),dtype=np.int8),(rows,cols)),shape=(N,N))
        probes=[]
        for p in pts:
            if sum(p)!=D+1: continue
            boxes=tuple(box(t,tuple(x+a-b for x,a,b in zip(t,c,p)))
                        for t in product(*(range(x+1) for x in p)))
            probes.append((p,boxes))
        self.probes=sorted(probes,key=lambda item:len(item[1]))
        self.syms=[q for q in permutations(range(4)) if tuple(c[i] for i in q)==c]
        options=[]
        for q in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
            roots=[]
            for A,B in product(chains(c[q[0]],c[q[1]]),chains(c[q[2]],c[q[3]])):
                if abs(len(A)-len(B))!=1: continue
                short,long,swap=(A,B,False) if len(A)<len(B) else (B,A,True)
                for omit in range(len(long)):
                    rhs=list(reversed(long[:omit]+long[omit+1:]))
                    F=0
                    for a,b in zip(short,rhs):
                        ab=b+a if swap else a+b
                        p=[0]*4
                        for i,j in enumerate(q):p[j]=ab[i]
                        F|=1<<self.ind[tuple(p)]
                    roots.append(F)
            options.append((len(roots),q,roots))
        self.raw,self.pair,roots=min(options)
        self.roots=[]
        seen=set()
        for F in roots:
            if F in seen: continue
            self.roots.append(F)
            points=[pts[i] for i in bits(F)]
            for q in self.syms:
                for flip in (False,True):
                    seen.add(sum(1<<self.ind[tuple(c[j]-f[k] if flip else f[k] for j,k in enumerate(q))]
                                 for f in points))
        for F in self.roots:
            for i in bits(F): assert self.comp[i]&F == 1<<i

    def maximum(self,U):
        if not U: return 0
        ids=np.fromiter(bits(U),dtype=np.int32,count=U.bit_count())
        M=self.mat[ids,:][:,ids]
        match=maximum_bipartite_matching(M,perm_type='column')
        w=int((match<0).sum())
        if w<self.need: return 0
        rev={int(ids[j]):int(ids[i]) for i,j in enumerate(match) if j>=0}
        L=sum(1<<int(i) for i in ids[match<0]); new=L; R=0
        while new:
            r=reduce(or_,(self.up[i] for i in bits(new)),0)&U&~R
            R|=r
            new=sum(1<<rev[i] for i in bits(r))&~L
            L|=new
        A=L&~R
        assert A.bit_count()==w
        assert all(self.comp[i]&A==1<<i for i in bits(A))
        return A

    def solve(self,seconds):
        if self.r==self.w: return 'width'
        self.end=monotonic()+seconds
        self.done=0
        for F in self.roots:
            self.F=F
            self.need=self.r+1-F.bit_count()
            U=self.full & ~reduce(or_,(self.comp[i] for i in bits(F)),0)
            self.seen=set()
            result=self.node(U)
            if result is not None: return result
            self.done+=1
        return 'closed'

    def node(self,U):
        if monotonic()>self.end: return 'timeout'
        self.log['nodes']+=1
        if U in self.seen: return
        self.seen.add(U)
        if U.bit_count()<self.need: return
        A=self.maximum(U) if self.need>0 else 0
        if A.bit_count()<self.need: return
        F=self.F; best=None; bestscore=None
        for p,boxes in self.probes:
            opts=[]
            for B in boxes:
                if B&F: continue
                if not B&A: break
                opts.append(B&U)
            else:
                if not opts:
                    self.log['forced_probe']+=1
                    return
                opts.sort(key=int.bit_count)
                minimal=[]
                for b in opts:
                    if not any(z&b==z for z in minimal): minimal.append(b)
                score=(len(minimal),-min((b&A).bit_count() for b in minimal),-min(b.bit_count() for b in minimal))
                if bestscore is None or score<bestscore:
                    bestscore,best=score,minimal
        if best is None:
            W=F|A
            assert W.bit_count()>self.r and all((self.comp[i]&W)==1<<i for i in bits(W))
            cert={p:next(j for j,B in enumerate(boxes) if not B&W) for p,boxes in self.probes}
            return ('witness',[self.pts[i] for i in bits(W)],cert)
        self.log['branch']+=1
        for b in best:
            result=self.node(U&~b)
            if result is not None: return result
'''
(work/"search.py").write_text(src)
exec(src)
parents,cases=grids()
print("WORK",work,"parents",parents,"residual counts by sum",sorted(Counter(map(sum,cases)).items()),flush=True)
closed=[];pending=[];stats=Counter()
for c in cases:
    g=Grid(c)
    status=g.solve(1.5)
    stats.update(g.log)
    if status in ('width','closed'):
        closed.append((c,status,g.r,getattr(g,'raw',0),len(getattr(g,'roots',[])),dict(g.log)))
    elif status=='timeout':
        pending.append(c)
        print("pending",c,"rank",g.r,"width",g.w,"roots",g.done,"/",len(g.roots),"raw",g.raw,dict(g.log),flush=True)
    else:
        print("RESIDUAL WITNESS",c,status,flush=True)
        pending.append(c)
(work/"first.txt").write_text(repr((closed,pending)))
print("closed",len(closed),"by sum",sorted(Counter(sum(x[0]) for x in closed).items()),"pending",pending,"stats",stats,flush=True)
```
