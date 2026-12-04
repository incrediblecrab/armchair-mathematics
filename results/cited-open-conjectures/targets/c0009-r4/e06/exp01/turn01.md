```python
import tempfile, pathlib, time
work = pathlib.Path(tempfile.mkdtemp(prefix="ref405_"))
print("WORK", work, flush=True)
src = r'''
from itertools import combinations
from functools import lru_cache
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from time import monotonic

N=40
V=range(N)
pairs=list(combinations(V,2))
eid={p:k+1 for k,p in enumerate(pairs)}
def e(x,y):
    return eid[(x,y) if x<y else (y,x)]
def perimeter(q):
    return [e(q[i-1],q[i]) for i in range(len(q))]
alt=(0,9,1,8,2,7,3,6,4,5)
orders=(alt,tuple(9-i for i in alt))
def certificate(model):
    blue=set(model)&set(eid.values())
    f={(i,j):int(e(i,j) not in blue) for i,j in pairs}
    g=f.copy()
    for t in range(3,11):
        f,g=({(i,j):int(e(i,j) not in blue)*sum(g[k,j] for k in range(i+1,j)) for i,j in pairs},
             {(i,j):int(e(i,j) not in blue)*sum(f[i,k] for k in range(i+1,j)) for i,j in pairs})
    c=sum(all(z in blue for z in perimeter(q)) for q in combinations(V,5))
    return (sum(f.values()),sum(g.values()),c),hex(sum(1<<(z-1) for z in blue))

class Full:
    def __init__(self,u,v,A,B,s,solver='g4'):
        self.u,self.v,self.A,self.B,self.s=u,v,A,B,s
        p=self.p=IDPool(start_from=781)
        sol=self.sol=Solver(name=solver)
        new=p.id
        add=sol.add_clause
        def atmost(L,k):
            if k<len(L):
                for cl in CardEnc.atmost(L,bound=k,vpool=p,encoding=EncType.seqcounter).clauses: add(cl)
        def atleast(L,k): atmost([-z for z in L],len(L)-k)
        self.atmost,self.atleast=atmost,atleast
        # Exists a two-edge increasing blue path; two such paths close a C5.
        d={(x,y):new() for x,y in pairs if y-x>=2}
        for x,y,z in combinations(V,3):
            add([-e(x,y),-e(y,z),d[x,z]])
            if y>=x+2 and z>=y+2:
                add([-d[x,y],-d[y,z],-e(x,z)])
        # Prefix existence for inward red paths, retaining the actual linear cut.
        F=G={}
        for t in range(2,11):
            H,J={},{}
            for x,y in pairs:
                if y-x+1<t: continue
                a=[e(x,y)]; b=a.copy()
                if t>2:
                    a.append(-G[x+1,y]); b.append(-F[x,y-1])
                if t<10:
                    h=H[x,y]=new(); j=J[x,y]=new()
                    a.append(h); b.append(j)
                add(a); add(b)
            if t<10:
                for x,y in H:
                    if (x,y-1) in H:
                        add([-H[x,y-1],H[x,y]])
                        add([-J[x+1,y],J[x,y]])
            F,G=H,J
        add([e(u,v)])
        q=self.q={x:new() for x in A+B}
        for x,z in q.items():
            a,b=e(x,u),e(x,v)
            add([-z,a]); add([-z,b]); add([-a,-b,z])
        atleast([q[x] for x in A],s); atmost([q[x] for x in A],s)
        atleast([q[x] for x in B],12-s); atmost([q[x] for x in B],15-s)
        for side in (A,B):
            for x,y in combinations(side,2): add([-q[x],-q[y],-e(x,y)])
        for root,other in ((u,v),(v,u)):
            seq=[(root+i)%40 for i in range(1,40)]
            level={x:[new() for _ in range(3)] for x in seq}
            atleast([e(root,x) for x in seq],25)
            for x,L in level.items():
                add([-e(root,x),*L])
                for z in L: add([-z,e(root,x)])
                for i,j in combinations(L,2): add([-i,-j])
            add([level[other][1]])
            for side,r in ((A,0 if root==u else 2),(B,2 if root==u else 0)):
                for x in side: add([-q[x],level[x][r]])
            for r in range(3):
                atmost([level[x][r] for x in seq],9)
            for x,y in combinations(seq,2):
                edge=e(x,y)
                for r in range(3):
                    for k in range(r+1): add([-level[x][r],-level[y][k],-edge])
        # Saturate all but at most 9-s common B vertices with actual blue
        # matching edges. Edges not chosen for the matching remain optional.
        m=self.m={(x,y):new() for x in A for y in B}
        spare=[]
        for x in A: atmost([m[x,y] for y in B],1)
        for y in B:
            L=[m[x,y] for x in A]
            atmost(L,1)
            if s<9:
                z=new(); spare.append(z); L=L+[z]
            add([-q[y],*L])
        atmost(spare,9-s)
        for (x,y),z in m.items():
            add([-z,q[x]]); add([-z,q[y]]); add([-z,e(x,y)])
            # A blue K4 cannot have an outsider blue to both cyclic gap ends.
            K=sorted([u,v,x,y])
            for i,h in enumerate(K):
                j=K[(i+1)%4]
                for k in range(1,(j-h)%40):
                    w=(h+k)%40
                    add([-z,-e(h,w),-e(j,w)])
        # Direct 10-set tests when a short-arc red clique has been specified.
        # Guards are the holes: if they are all noncommon, S is the clique.
        for S in combinations(A,s):
            guard=[q[h] for h in A if h not in S]
            S=set(S)
            for out in combinations([x for x in V if x not in S],10-s):
                T=sorted(S.union(out))
                for pat in orders:
                    cl=[e(T[i],T[j]) for i,j in zip(pat,pat[1:]) if T[i] not in S or T[j] not in S]
                    add(guard+cl)
        self.counter={}
    def exactB(self,k):
        if k not in self.counter:
            gate=self.p.id()
            L=[self.q[x] for x in self.B]
            for cl in CardEnc.equals(L,bound=k,vpool=self.p,encoding=EncType.seqcounter).clauses:
                self.sol.add_clause([-gate,*cl])
            self.counter[k]=gate
        return self.counter[k]
    def run(self,asm,budget):
        self.sol.conf_budget(budget)
        r=self.sol.solve_limited(assumptions=asm)
        if r is True:
            cert,mask=certificate(self.sol.get_model())
            print("FULL MODEL",cert,"blue mask, lex pairs, least significant first",mask,flush=True)
            assert cert==(0,0,0)
        return r
def anchors(s):
    length={8:8,9:11}[s]
    for d in (length+1,39-length):
        for lo in range(1,(39-d)//2+1):
            hi=lo+d
            u,v=(lo,hi) if d==length+1 else (hi,lo)
            A=[(u+i)%40 for i in range(1,(v-u)%40)]
            B=[(v+i)%40 for i in range(1,(u-v)%40)]
            assert len(A)==length
            yield u,v,A,B
'''
(work/"engine.py").write_text(src)
import sys, json
sys.path.insert(0,str(work))
from engine import *
start=monotonic()
records=[]
for s in (9,8):
    for u,v,A,B in anchors(s):
        if monotonic()-start>258: break
        f=Full(u,v,A,B,s)
        a=f.run([],450)
        res=[]
        for k in range(12-s,16-s):
            r=a if a is not None else f.run([f.exactB(k)],350)
            res.append('U' if r is False else 'M' if r is True else '?')
            if r is True: break
        f.sol.delete()
        records.append([s,u,v,''.join(res)])
        (work/'round1.json').write_text(json.dumps(records))
        print("short common, oriented anchors, c=12..15:",records[-1],"seconds",round(monotonic()-start,1),flush=True)
        if 'M' in res: break
    if monotonic()-start>258 or any('M' in z[-1] for z in records): break
print("full-order UNSAT parent branches:",sum(z[-1].count('U') for z in records),
      "local-only exclusions counted: 0",flush=True)
```
