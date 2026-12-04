```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="slack10-"))
source = r'''
from math import comb
from collections import Counter
import gzip, json
import numpy as np

def L(a,r):
    return sum(comb(a,k) for k in range(r+1))

def products(p,q):
    return [L(p+2*i,i)*L(q+10-2*i,5-i) for i in range(6)]

def bits(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")

def members(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x

def build():
    masks=np.arange(1024)
    cnt=np.array([i.bit_count() for i in range(1024)],dtype=np.int8)
    pref=np.array([cnt[masks & ((1<<k)-1)] for k in range(11)])
    D=np.zeros((1024,1024),dtype=np.int8)
    for k,a in enumerate(pref):
        np.maximum(D,a[:,None]+a-k,out=D)
    T=sorted((u,w,c) for u in range(6) for c in range(6-u)
             for w in range(1024)
             if D[w,w]>=max(2*u,2*c+2*int(cnt[w])-10))
    u,w,c=np.asarray(T,dtype=np.int16).T
    j=cnt[w]+c-u
    assert min(j)==0 and max(j)==10
    esc=np.stack([pref[2*i,w]-u<i+np.maximum(0,j-5) for i in range(6)])
    adj=D[w[:,None],w]<np.maximum(u[:,None]+u,(cnt[w]+c)[:,None]+cnt[w]+c-10)
    assert not np.diag(adj).any() and np.array_equal(adj,adj.T)
    for i in range(6):
        a=T.index((i,(1<<(2*i))-1,5-i))
        assert np.all(adj[a] | ~esc[i])
    keep=np.flatnonzero(u+c<5)
    assert len(keep)+6==len(T)
    return [T[x] for x in keep],adj[np.ix_(keep,keep)],j[keep],esc[:,keep]

T,ADJ,J,ESC=build()
GROUP=sorted({(u,c) for u,w,c in T})
GID=np.array([GROUP.index((u,c)) for u,w,c in T])
DEG=np.stack([ADJ[:,GID==k].sum(axis=1) for k in range(len(GROUP))],axis=1)
assert [sum(u+c==r for u,w,c in T) for r in range(5)]==[1024,1124,696,268,60]

def gate(i,j):
    x=min(2*i,j,i+max(0,j-5)-1)
    y=min(j-x,10-2*i)
    return max(0,-x), ((1<<max(0,x))-1) | (((1<<y)-1)<<(2*i)), j-x-y

class Space:
    def __init__(self,p,q):
        self.p=p
        self.q=q
        self.gw=[comb(p,u)*comb(q,c) for u,c in GROUP]
        wt=np.array(self.gw,dtype=np.int64)[GID]
        degree=DEG@self.gw
        order=sorted(np.flatnonzero(wt),key=lambda v:(int(degree[v]),-int(wt[v]),T[v]))
        self.t=[T[v] for v in order]
        self.w=[int(wt[v]) for v in order]
        self.group=[bits(GID[order]==k) for k in range(len(GROUP))]
        self.all=(1<<len(order))-1
        self.ad=[bits(row) for row in ADJ[np.ix_(order,order)]]
        index={t:v for v,t in enumerate(self.t)}
        self.gate=[[index.get(gate(i,j),-1) for j in range(11)] for i in range(6)]
        self.out=[[bits(ESC[i,order] & (J[order]==j)) for j in range(11)] for i in range(6)]
        self.esc=[sum(int(ESC[i,v])<<i for i in range(6)) for v in order]
        for i in range(6):
            for j in range(11):
                g=self.gate[i][j]
                if g>=0:
                    assert (self.out[i][j]>>g)&1
                    # The gate dominates even the leftmost realization of every outsider.
                    def left(t):
                        u,w,c=t
                        return ((1<<(p-u))-1) | (w<<p) | (((1<<c)-1)<<(p+10))
                    b=left(self.t[g])
                    for v in members(self.out[i][j]):
                        a=left(self.t[v])
                        assert a.bit_count()==b.bit_count()
                        # Only positions at which a or b changes can matter.
                        diff=a^b
                        while diff:
                            k=diff&-diff
                            assert (a&(2*k-1)).bit_count()<=(b&(2*k-1)).bit_count()
                            diff-=k

    def raw(self,A):
        return sum(w*(A&g).bit_count() for w,g in zip(self.gw,self.group))

    def clique(self,A):
        while A:
            x=A&-A
            v=x.bit_length()-1
            yield v
            A &= self.ad[v]

    def cover(self,A,cap):
        r=self.w.copy()
        cost=0
        charges=[]
        while A:
            C=list(self.clique(A))
            d=min(r[v] for v in C)
            cost+=d
            if cost>cap:
                return None
            charges.append(d)
            for v in C:
                r[v]-=d
                if not r[v]:
                    A ^= 1<<v
        return cost,charges

    def unitvector(self,A):
        out=[]
        for group in self.group:
            S=A&group
            k=0
            while S:
                for v in self.clique(S):
                    S ^= 1<<v
                k+=1
            out.append(k)
        return out

    def solve(self,cap,ledger):
        stats=Counter()
        top=[0]*11
        example=[]
        def record(path,kind,bound,vector=None):
            stats[kind]+=1
            if path:
                top[path[0][1]]=max(top[path[0][1]],bound)
            ledger.write(json.dumps([path,kind,bound,vector],separators=(",",":"))+"\n")
            if kind=="cover" and not example:
                example.extend([path,bound,len(vector),sorted(Counter(vector).items())])
        def visit(A,E,path):
            ub=self.raw(A)
            if ub<=cap:
                record(path,"raw",ub)
                return
            if E!=63:
                i=next(i for i in (2,3,1,4,0,5) if not E>>i&1)
                stats["split"]+=1
                for j,g in enumerate(self.gate[i]):
                    if g>=0 and A>>g&1:
                        visit(A&~self.ad[g],E|self.esc[g],path+[(i,j)])
                    A &= ~self.out[i][j]
                return  # the remaining families do not escape split i
            cv=self.cover(A,cap)
            if cv is not None:
                record(path,"cover",*cv)
                return
            # Exact fallback; a vertex with a conflict cannot be a forced gate.
            pivot=max(members(A),key=lambda v:self.w[v]*(A&self.ad[v]).bit_count())
            if not (A&self.ad[pivot]):
                ts=[self.t[v] for v in members(A)]
                p,q=self.p,self.q
                for u,w,c in ts:
                    for v,z,d in ts:
                        assert max(0,p-u-v)+(w&z).bit_count()+max(0,c+d-q)>=p
                        assert max(0,u+v-p)+10-(w|z).bit_count()+max(0,q-c-d)>=q
                raise RuntimeError(("WIN",p,q,ub,ts))
            stats["binary"]+=1
            visit(A&~self.ad[pivot],E,path+[("take",pivot)])
            visit(A^(1<<pivot),E,path+[("drop",pivot)])
        visit(self.all,0,[])
        return dict(stats),top,example
'''
(work/"engine.py").write_text(source)
import sys
sys.path.insert(0,str(work))
import engine as e
from math import comb

def gap(N):
    return comb(N+6,5)-6*sum(a*comb(N,r) for r,a in enumerate((1024,562,232,67,12)))
d=[gap(357+k) for k in range(6)]
fd=[]
while d:
    fd.append(d[0])
    d=[b-a for a,b in zip(d,d[1:])]
assert all(x>0 for x in fd)
print("workspace",work,"tail forward differences at 357",fd,flush=True)

p,q=2,3
sp=e.Space(p,q)
P=e.products(p,q)
with e.gzip.open(work/"p2q3-branches.jsonl.gz","wt") as f:
    stats,top,example=sp.solve(max(P),f)
print("p,q",p,q,"products",P,"escape bounds by first rank offset",top,
      "nodes",stats,"first cover [path,cost,terms,charge histogram]",example,flush=True)

# A single parameter-independent integer clique cover per weight class.
# Record each actual clique by its type triples, not by a hash.
sp=e.Space(5,5)
vec=sp.unitvector(sp.all)
with e.gzip.open(work/"root-unit-cliques.jsonl.gz","wt") as f:
    for k,g in enumerate(sp.group):
        while g:
            C=list(sp.clique(g))
            f.write(e.json.dumps([k,[sp.t[v] for v in C]])+"\n")
            for v in C:
                g^=1<<v
unresolved=[]
total=0
for p in range(2,179):
    for q in range(p,357-p):
        total+=1
        ub=sum(a*comb(p,u)*comb(q,c) for a,(u,c) in zip(vec,e.GROUP))
        if ub>max(e.products(p,q)):
            unresolved.append((p,q))
print("root unit cover",list(zip(e.GROUP,vec)),"parameter pairs",total,
      "closed at singleton corners",total-len(unresolved),"remaining",len(unresolved),
      "largest remaining N",max((p+q for p,q in unresolved),default=None),
      "largest remaining q",max((q for p,q in unresolved),default=None),flush=True)
```
