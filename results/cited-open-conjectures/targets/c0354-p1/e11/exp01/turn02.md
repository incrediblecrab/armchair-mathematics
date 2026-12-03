```python
from pathlib import Path
import sys
work = next(p.parent for p in Path(".").glob("trace15-*/cover-2-2.jsonl.gz"))
sys.path.insert(0,str(work))
import trace as _stdlib_or_local
import importlib.util
spec = importlib.util.spec_from_file_location("trace15", work/"trace.py")
tr = importlib.util.module_from_spec(spec)
sys.modules["trace15"] = tr
spec.loader.exec_module(tr)

src = r'''
from trace15 import *
from random import Random
from itertools import accumulate

class Instance:
    def __init__(self,p,q):
        self.p,self.q=p,q
        V=types(p,q)
        R,group,W=quotient(V,p,q)
        self.R,self.W=R,W
        self.G=Graph(R)
        self.row=lru_cache(maxsize=384)(self.G.row)
        self.B=max(benchmarks(p,q))
        self.planes=[pack(np.array([(w>>j)&1 for w in W],dtype=np.uint8))
                     for j in range(max(W).bit_length())]
        self.seeds=[]
        for r in range(8):
            P={g for u,g in zip(V,group) if product(u,r) and u[0]+u[2]<7}
            tops=[g for u,g in zip(V,group) if product(u,r) and u[0]+u[2]==7]
            for t in tops or [None]:
                Q=P if t is None else P|{t}
                m=pack(np.array([i in Q for i in range(len(R))],dtype=np.uint8))
                self.seeds.append((r,t,m))
        self.V,self.group=V,group
        a,s,b=np.asarray(R,dtype=np.int32).T
        sizes=np.array([int(t).bit_count() for t in s])
        self.dom_masks=[]
        for j in J:
            c=np.array([(int(t)&((1<<j)-1)).bit_count() for t in s])
            f=c-a
            g=c-sizes-b
            self.dom_masks.append(({h:pack(f<=h) for h in range(int(f.min()),int(f.max())+1)},
                                   {h:pack(g<=h) for h in range(int(g.min()),int(g.max())+1)}))

    def weight(self,mask):
        return sum((mask&m).bit_count()<<j for j,m in enumerate(self.planes))

    def domin(self,i):
        a,s,b=self.R[i]
        m=self.G.full
        for j,(f,g) in enumerate(self.dom_masks):
            c=(s&((1<<j)-1)).bit_count()
            m &= f[c-a] & g[c-s.bit_count()-b]
        if a+b==7: m &= ~self.G.top | (1<<i)
        return m

    def choose(self,D):
        out=[(self.weight(D&m),r,t,D&m) for r,t,m in self.seeds]
        return sorted(out,key=lambda el:-el[0])

    def pivot(self,D,depth):
        rank=self.choose(D)
        _,_,_,A=rank[0]
        B=next((m for _,_,_,m in rank[1:] if m!=A),0)
        rng=Random(1701+depth)
        trials=[]
        for src,other in [(A,B),(B,A)]:
            indices=list(bits(src&~other))
            if len(indices)>1200: indices=rng.sample(indices,1200)
            for i in indices:
                dm=self.domin(i)
                N=self.row(i)
                v=self.weight(dm & src)
                h=self.weight(other & ~N)
                score=(min(h,v), h*v, min((D&~N).bit_count(),(dm&D).bit_count()))
                trials.append((score,i))
        if not trials or max(trials)[0][0]==0:
            indices=list(bits(D))
            if len(indices)>400: indices=rng.sample(indices,400)
            for i in indices:
                v=self.weight(self.domin(i)&D)
                h=self.weight(D&~self.row(i))
                trials.append(((min(v,h),v*h,0),i))
        return max(trials)[1]

    def cover(self,D,folder,tag,mode=0):
        best=self.choose(D)
        lw,r,_,A=best[0]
        rival=next((m for _,_,_,m in best[1:] if m!=A),0)
        # Reindex locally. The vertex ordering affects efficiency, not validity.
        cost={}
        for i in bits(D):
            N=self.row(i)
            holes=(A if not (A>>i)&1 else D&~A)&~N
            cost[i]=self.weight(holes) if mode else holes.bit_count()
        ax=set(bits(A)); bx=set(bits(rival))
        order=sorted(cost,key=lambda i:(i in ax,cost[i],i not in bx,-self.W[i],self.R[i]))
        S=[self.R[i] for i in order]
        G=Graph(S)
        adj=lru_cache(maxsize=256)(G.row)
        weights=[self.W[i] for i in order]
        anchor=pack(np.array([i in ax for i in order]))
        active=G.full
        ub=num=0
        name=folder/f"branch-{self.p}-{self.q}-{tag}-{mode}.gz"
        with gzip.open(name,"wt",compresslevel=1) as out:
            print(json.dumps({"order":order}),file=out)
            while active:
                i=lowbit(active)
                C=[i]
                avail=active & ~adj(i)
                x=avail & anchor
                if x:
                    j=lowbit(x); C.append(j); avail &= ~adj(j)
                while avail:
                    j=lowbit(avail); C.append(j); avail &= ~adj(j)
                m=min(weights[i] for i in C)
                for i in C:
                    weights[i]-=m
                    if not weights[i]: active ^= 1<<i
                ub+=m; num+=1
                print(json.dumps([m,C],separators=(",",":")),file=out)
        print("LEAF",tag,"nv",len(order),"anchor r",r,"lower",lw,"upper",ub,"delta",ub-self.B,flush=True)
        return ub,name

def branch22(folder,limit=220):
    s=time.monotonic()
    I=Instance(2,2)
    root=I.G.full
    tree=folder/"tree-2-2.jsonl"
    todo=[("R",root)]
    unresolved=[]
    with tree.open("w") as out:
        while todo and time.monotonic()-s<limit:
            tag,D=todo.pop()
            if tag!="R":
                ub,name=I.cover(D,folder,tag)
                if ub<=I.B:
                    print(json.dumps([tag,"leaf",name.name,ub]),file=out,flush=True)
                    continue
            if len(tag)>7:
                unresolved.append(tag)
                continue
            i=I.pivot(D,len(tag))
            stay=D&I.row(i)
            drop=D&~I.domin(i)
            assert (stay!=D and drop!=D)
            print("FORK",tag,I.R[i],"children",stay.bit_count(),drop.bit_count(),
                  "product LBs",I.choose(stay)[0][0],I.choose(drop)[0][0],flush=True)
            print(json.dumps([tag,"pivot",i,I.R[i]]),file=out,flush=True)
            todo.extend([(tag+"-",drop),(tag+"+",stay)])
    print("TREE",tree,"unresolved",unresolved+[tag for tag,D in todo],
          "sec",round(time.monotonic()-s,1),flush=True)
'''
(work/"branch15.py").write_text(src)
from branch15 import branch22
branch22(work)
```
