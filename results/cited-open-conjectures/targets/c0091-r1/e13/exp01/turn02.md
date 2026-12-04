```python
import os, tempfile, subprocess, sys
work = tempfile.mkdtemp(prefix="tutte17_", dir=".")
print("work", work, flush=True)
src = r'''
from itertools import combinations as C, permutations, product
from collections import Counter
import sys,time,os,json
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool

PATS=[(k,p) for k,ps in enumerate([
[(1,11),(3,9),(5,7)],[(1,1,9),(1,3,7),(1,5,5),(3,3,5)],
[(1,1,1,7),(1,1,3,5),(1,3,3,3)],[(1,1,1,1,5),(1,1,1,3,3)],
[(1,1,1,1,1,3)],[(1,1,1,1,1,1,1)]]) for p in ps]
S=[(0,1),(0,4),(2,4),(0,5),(3,5),(1,6),(2,6),(1,7),(3,7),(2,8),(3,8)]
fixed=set(S+[(i,i+5) for i in range(4,9)])
def adj(edges):
    N=[[] for _ in range(26)]
    for i,j in edges:N[i].append(j);N[j].append(i)
    return N
def valid(N,c):
    return len(c)==26 and all(len(n)==3 and c[i] not in {c[j] for j in n} and len({c[j] for j in n})==2 for i,n in enumerate(N))
def solver4(N,proof=False):
    v=lambda i,x:1+4*i+x
    f=[[v(0,0)],[v(1,1)]]
    for i,n in enumerate(N):
        f.append([v(i,x) for x in range(4)])
        f.extend([-v(i,x),-v(i,y)] for x,y in C(range(4),2))
        for j in n:
            if i<j:f.extend([-v(i,x),-v(j,x)] for x in range(4))
        for row in list(permutations(range(4),3))+[(x,x,x) for x in range(4)]:
            f.append([-v(j,x) for j,x in zip(n,row)])
    with Solver(name='glucose42',bootstrap_with=f,with_proof=proof) as t:
        if not t.solve():
            if proof:return f,t.get_proof()
            return None
        m=set(t.get_model());c=[next(x for x in range(4) if v(i,x) in m) for i in range(26)]
        assert valid(N,c)
        return c

class Synth:
    def __init__(self,k,p):
        self.t=t=Solver(name='cadical195')
        self.pool=pool=IDPool()
        self.V=V=lambda *key:pool.id(key)
        self.true=h=V('const');t.add_clause([h])
        def add(*ls):
            if h in ls or any(-i in ls for i in ls):return
            t.add_clause([i for i in ls if i!=-h])
        self.add=add
        block=[-1]*(14+k);bs=[]
        for i,a in enumerate(p):
            bs.append(list(range(len(block),len(block)+a)));block.extend([i]*a)
        self.edges=edges={}
        for i,j in C(range(26),2):
            if (i,j) in fixed:e=h
            elif i<9 or (block[i]>=0 and block[j]>=0 and block[i]!=block[j]):e=-h
            else:e=V('e',i,j)
            edges[i,j]=e
        def E(i,j):return edges[min(i,j),max(i,j)]
        self.A=A=[[j for j in range(26) if j!=i and E(i,j)!=-h] for i in range(26)]
        def eqcard(ls,d):
            if d==0:
                for a in ls:add(-a)
            elif d==len(ls):
                for a in ls:add(a)
            else:
                for cl in CardEnc.equals(ls,d,vpool=pool,encoding=EncType.seqcounter).clauses:add(*cl)
        for i in range(9,26):
            eqcard([E(i,j) for j in A[i] if E(i,j)!=h],3-sum(E(i,j)==h for j in A[i]))
        # Lex leaders for individual transpositions, using all edge coordinates.
        def lex(perm):
            pre=h
            for i,j in C(range(9,26),2):
                a,b=E(i,j),E(perm[i],perm[j])
                if a==b:continue
                add(-pre,-a,b)
                q=pool.id()
                add(-pre,a,b,q);add(-pre,-a,-b,q)
                pre=q
        def swap(xs,ys,extra=()):
            g=list(range(26))
            for a,b in list(zip(xs,ys))+list(extra):g[a],g[b]=b,a
            lex(g)
        for part in [list(range(14,14+k))]+bs:
            for a,b in C(part,2):swap([a],[b])
        for a,b in C(bs,2):
            if len(a)==len(b):swap(a,b)
        for pairs in [[(9,11),(10,12)],[(9,10),(11,12)],[(9,12),(10,11)]]:
            swap([],[],pairs)
        # Equality relation on 26 colours, with triangles enforcing transitivity.
        self.Q=Q=lambda i,j:V('q',min(i,j),max(i,j))
        for a,b,c in C(range(26),3):
            x,y,z=Q(a,b),Q(a,c),Q(b,c)
            add(-x,-y,z);add(-x,-z,y);add(-y,-z,x)
        for i,n in enumerate(A):
            ss={j:V('singleton',i,j) for j in n}
            eqcard(list(ss.values()),1)
            for j in n:
                add(-ss[j],E(i,j));add(-E(i,j),-Q(i,j))
            for j,l in C(n,2):
                q=Q(j,l)
                add(-ss[j],-E(i,l),-q);add(-ss[l],-E(i,j),-q)
                add(-E(i,j),-E(i,l),ss[j],ss[l],q)
    def candidate(self):
        m=set(self.t.get_model())
        es=[ij for ij,e in self.edges.items() if e in m]
        N=adj(es);c=[next((j for j in range(i) if self.Q(i,j) in m),i) for i in range(26)]
        assert valid(N,c)
        seen={0};todo=[0]
        while todo:
            for w in N[todo.pop()]:
                if w not in seen:seen.add(w);todo.append(w)
        if len(seen)!=26:
            self.add(*(e for (a,b),e in self.edges.items() if (a in seen)!=(b in seen)))
            return None
        return es,N,c
    def cut(self,c):
        # Bad = a monochromatic edge, or a vertex whose neighbour colours
        # are all equal or include three distinct colours. Degree is already 3.
        h=self.true;bad=[e for (i,j),e in self.edges.items() if c[i]==c[j] and e!=-h]
        for i,n in enumerate(self.A):
            if i<9:continue  # N is fixed, and the witness passed there
            present=[]
            for x in range(4):
                ls=[self.edges[min(i,j),max(i,j)] for j in n if c[j]==x]
                if not ls:a=-h
                elif h in ls:a=h
                elif len(ls)==1:a=ls[0]
                else:
                    a=self.pool.id();self.add(-a,*ls)
                    for e in ls:self.add(-e,a)
                present.append(a)
            for x in range(4):
                others=[p for j,p in enumerate(present) if j!=x]
                if h in others or present[x]==-h:continue
                z=self.pool.id();bad.append(z)
                for a in others:self.add(-z,-a)
            for tri in C(present,3):
                if -h in tri:continue
                z=self.pool.id();bad.append(z)
                for a in tri:self.add(-z,a)
        self.add(*bad)
def run(idx,seconds):
    k,p=PATS[idx];g=Synth(k,p);t0=time.monotonic();n=d=0
    file=os.path.join(os.path.dirname(__file__),'cuts%d'%idx)
    if os.path.exists(file):
        for line in open(file):
            c=list(map(int,line.strip()));g.cut(c);n+=1
    old=n;out=open(file,'a',buffering=1)
    while time.monotonic()-t0<seconds:
        g.t.conf_budget(18000)
        ans=g.t.solve_limited()
        if ans is None:continue
        if not ans:
            print("EXHAUSTED",idx,k,p,n,d,flush=True);break
        ob=g.candidate()
        if ob is None:d+=1;continue
        es,N,un=ob
        c=solver4(N)
        if c is None:
            f,pr=solver4(N,True)
            fn=os.path.join(os.path.dirname(__file__),'found%d.json'%idx)
            json.dump(dict(edges=es,witness=un,cnf=f,drat=pr),open(fn,'w'))
            print("FOUND",idx,es,un,fn,len(pr),flush=True);break
        out.write(''.join(map(str,c))+'\n');g.cut(c);n+=1
    print("run",idx,k,p,"prior",old,"new",n-old,"disconnected",d,"seconds",round(time.monotonic()-t0,2),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),float(sys.argv[2]))
'''
open(work+"/search.py","w").write(src)
for i in [13,12,0,3]:
    subprocess.run([sys.executable,work+"/search.py",str(i),"47"],check=True)
```
