```python
from pathlib import Path
import zlib, base64, time
core = r'''
from itertools import combinations as C, permutations, product
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, ITotalizer
import time

V=range(15)
bounds=((0,1,6),(0,3,3),(0,5,0),(1,1,2),(1,2,0))
def partitions(n,hi=15):
    if not n: yield ()
    for k in range(min(n,hi),2,-1):
        for p in partitions(n-k,k): yield (k,)+p
shapes=[p for p in partitions(15) if len(p)>1]
@lru_cache(None)
def neck(n):
    ws={(0,)*n,(1,)*n}
    for t in (1,2):
        for lens in product(range(n),repeat=t):
            if sum(lens)!=n-t: continue
            for bs in product(*(range(d+1) for d in lens)):
                w=sum(((2,)+(1,)*b+(0,)*(d-b) for d,b in zip(lens,bs)),())
                ws.add(min(w[j:]+w[:j] for j in range(n)))
    return sorted(ws)
def words(p):
    def rec(i,left,old,seq):
        if i==len(p):
            if not left and 1<=seq.count(0)<=6: yield seq
            return
        for w in neck(p[i]):
            t=w.count(2)
            if t>left or (i and p[i]==p[i-1] and w<old) or seq.count(0)+w.count(0)>6: continue
            yield from rec(i+1,left-t,w,seq+w)
    return list(rec(0,2,(),()))
def shape(s):
    seen=0; ns=[]
    for i in V:
        if seen>>i&1: continue
        n=0
        while not seen>>i&1:
            seen|=1<<i; n+=1; i=s[i]
        ns.append(n)
    return tuple(sorted(ns,reverse=True))
class Base:
    def __init__(self,p):
        self.p=p
        self.pool=g=IDPool()
        self.cn=f=[]
        self.arc=d={(i,j):g.id() for i in V for j in V if i!=j}
        e={}
        for i,j in C(V,2):
            a,b=d[i,j],d[j,i]; c=e[i,j]=e[j,i]=g.id()
            f.extend(([a,b,c],[-a,-b],[-a,-c],[-b,-c]))
        for i,j,k in C(V,3):
            a,b,c=e[i,j],e[i,k],e[j,k]
            f.extend(([-a,-b,c],[-a,-c,b],[-b,-c,a]))
        for i in V:
            f.extend(CardEnc.equals([e[i,j] for j in V if i!=j],2,vpool=g).clauses)
        self.s=s=[]
        for n in p:
            a=len(s); s.extend(list(range(a+1,a+n))+[a])
        for i in V:f.append([d[i,s[i]]])
        flags={h:[] for h in (3,4,5)}
        for i in V:
            relax={h:g.id() for h in flags}
            for h in flags:flags[h].append(relax[h])
            f.extend(([-relax[3],relax[4]],[-relax[4],relax[5]]))
            for arr in ([d[i,j] for j in V if j!=i],[d[j,i] for j in V if j!=i]):
                prev={}
                for j,x in enumerate(arr):
                    cur={}
                    for k in range(1,min(5,j+1)+1):
                        z=cur[k]=g.id()
                        stem=[-z]+([prev[k]] if k in prev else [])
                        f.append(stem+[x])
                        if k>1:f.append(stem+[prev[k-1]])
                    prev=cur
                f.append([prev[2]])
                for h in flags:f.append([relax[h],prev[h]])
        gs=[g.id() for _ in bounds]; f.append(gs)
        for h in flags:
            caps=[sum(t[:h-2]) for t in bounds]
            with ITotalizer(lits=flags[h],ubound=max(caps),top_id=g.top) as it:
                f.extend(it.cnf.clauses); g.top=it.top_id
                f.append([-it.rhs[max(caps)]])
                for a,c in zip(gs,caps):f.append([-a,-it.rhs[c]])
        self.ex=Counter()
        for k in range(2,5):
            for ii in C(V,k):
                for pp in permutations(ii):
                    if any(i==j for i,j in zip(ii,pp)):continue
                    aa=[(i,s[j]) for i,j in zip(ii,pp)]
                    if any(i==j or s[j]==i for i,j in aa):continue
                    sp=s.copy()
                    for i,j in aa: sp[i]=j
                    ns=shape(sp)
                    if ns[-1]<3 or len(ns)>len(p) or (len(ns)==len(p) and ns<=p): continue
                    f.append([-d[i,j] for i,j in aa]);self.ex[k]+=1
    def cut(self,ws):
        if len(ws)==1:
            w=ws[0]
            return [[-self.arc[i,j]] for i in V if w[i]==0 for j in V if w[j]==1]
        g=self.pool
        A=[g.id() for _ in V]; B=[g.id() for _ in V]
        f=[[-A[i],-B[j],-self.arc[i,j]] for i in V for j in V if i!=j]
        sel=[]
        for w in ws:
            z=g.id();sel.append(z)
            for i,a in enumerate(w):
                if a<2:f.append([-z,(A,B)[a][i]])
        return f+[sel]
    def decode(self,model):
        pos=set(x for x in model if x>0)
        return [sum(1<<j for j in V if i!=j and self.arc[i,j] in pos) for i in V]
def cycle(rows):
    end=[0]*(1<<15);end[1]=1
    for m in range(1,1<<15,2):
        tail=end[m]
        while tail:
            b=tail&-tail;tail-=b
            nxt=rows[b.bit_length()-1]&~m
            while nxt:
                x=nxt&-nxt;nxt-=x;end[m|x]|=x
    m=(1<<15)-1
    ends=end[m]&sum(1<<i for i in V if rows[i]&1)
    if not ends:return None
    j=(ends&-ends).bit_length()-1
    seq=[j]
    while j:
        m^=1<<j
        j=next(i for i in V if (end[m]>>i)&(rows[i]>>j)&1)
        seq.append(j)
    return seq[::-1]
def replay(cn,proof):
    digest=sha256();adds=0
    with Solver(name='m22',bootstrap_with=cn) as ck:
        for line in proof:
            if line.startswith('d '):continue
            c=list(map(int,line.split()));assert c.pop()==0
            assert not ck.propagate(assumptions=[-x for x in c])[0],('not RUP',adds,line)
            ck.add_clause(c);adds+=1;digest.update((line+'\n').encode())
            if not c:return adds,digest.hexdigest()
        assert not ck.propagate()[0],('missing conflict',adds)
        digest.update(b'0\n');return adds+1,digest.hexdigest()
def trial(b,ws,budget=10000,check=True):
    cn=b.cn+b.cut(ws); t=time.monotonic()
    with Solver(name='g4',bootstrap_with=cn,with_proof=check) as sol:
        sol.conf_budget(budget);ans=sol.solve_limited()
        conf=sol.accum_stats()['conflicts']
        proof=sol.get_proof() if check and ans is False else None
        rows=b.decode(sol.get_model()) if ans is True else None
    dt=time.monotonic()-t
    verified=replay(cn,proof) if proof is not None else None
    return ans,conf,round(dt,3),round(time.monotonic()-t-dt,3),verified,rows
'''
print("Reusable standalone core (zlib/base85):",base64.b85encode(zlib.compress(core.encode(),9)).decode(),flush=True)
exec(core)
print("canonical words",[(p,len(words(p))) for p in shapes],flush=True)
start=time.monotonic()
for p in [(12,3),(8,7),(5,5,5),(3,3,3,3,3)]+[p for p in shapes if p not in [(12,3),(8,7),(5,5,5),(3,3,3,3,3)]]:
    if time.monotonic()-start>235: break
    b=Base(p);ws=words(p)
    ans,n,t,rt,cert,rows=trial(b,ws,6000)
    print("GROUP",p,len(ws),dict(b.ex),ans,n,t,rt,cert,flush=True)
    if rows:
        cy=cycle(rows)
        print("orientation masks",rows,"Hamilton witness",cy,flush=True)
        if cy is None:break
    if ans is None and p in [(12,3),(8,7)]:
        for j in (0,len(ws)//3,2*len(ws)//3,len(ws)-1):
            res=trial(b,[ws[j]],3000)
            print("single",p,j,ws[j].count(0),res[:5],
                  (res[5],cycle(res[5])) if res[5] else None,flush=True)
```
