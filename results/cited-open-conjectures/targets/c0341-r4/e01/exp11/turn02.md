```python
from pathlib import Path
import sys, time, json
work=Path("/tmp/hexladder-46wz4ipw")
sys.path.insert(0,str(work))
engine=r'''
from lad import *
from fractions import Fraction
from math import gcd,lcm
from scipy.optimize import linprog
import random,time
NEG=-(1<<48)

class Transfer:
    def __init__(self,h,p,S,m,k):
        self.p=p; self.m=m; self.S=S; self.L=L=2*k-3
        G=self.G=graph(h,p,S,m,k)
        self.V=V=sorted(v for v in G if v[0]<p)
        self.d=len(V); vi={v:i for i,v in enumerate(V)}
        def idx(v): return vi[(v[0]%p,*v[1:])]
        self.idx=idx
        inner=[]; cross=[]
        for u,v in G.edges:
            a,b=u[0]//p,v[0]//p
            if u[:3]==v[:3] and u[2]!='U': continue
            if a==b==0: inner.append((idx(u),idx(v)))
            if (a,b)==(0,1): cross.append((idx(u),idx(v)))
            if (a,b)==(1,0): cross.append((idx(v),idx(u)))
        B=self.B=sorted({u for u,v in cross})
        if len(B)>7: raise ValueError(('large boundary',len(B)))
        self.nst=1<<len(B); ghosts=list(range(-len(B),0))
        self.output=tuple(ghosts+B)
        ghost=dict(zip(B,ghosts))
        self.un=[i for i,v in enumerate(V) if v[2]=='U']
        self.lads=[]
        scopes=[(i,) for i in self.un]
        for e in S:
            rail=[[vi[(*e,j,s)] for s in (0,1)] for j in range(L+1)]
            port=tuple(rail[0]+rail[-1])
            scopes.append(tuple(sorted(port))); self.lads.append((rail,port))
            assert port==tuple(sorted(port))
        pairs=inner+[(ghost[u],v) for u,v in cross]
        self.pair=[np.array([[0,0],[0,NEG]],dtype='int64') for _ in pairs]
        scopes+=list(tuple(sorted(uv)) for uv in pairs)
        alive=set(range(len(scopes)))
        def union(ids):
            return tuple(sorted(set().union(*(scopes[i] for i in ids))))
        left=set(union(alive))-set(self.output)
        self.plan=[]
        def shapes(ids,U):
            return [(i,tuple(2 if u in scopes[i] else 1 for u in U)) for i in ids]
        while left:
            def bucket(v):
                ids=sorted(i for i in alive if v in scopes[i])
                return ids,union(ids)
            def cost(v):
                ids,U=bucket(v)
                return len(U),-len(ids),v
            v=min(left,key=cost); ids,U=bucket(v)
            if len(U)>20: raise ValueError(('large tensor',len(U)))
            rest=tuple(x for x in U if x!=v)
            self.plan.append((shapes(ids,U),U.index(v),rest,v))
            left.remove(v); alive.difference_update(ids); alive.add(len(scopes)); scopes.append(rest)
        assert union(alive)==self.output
        self.last=shapes(sorted(alive),self.output)
        self.bits=[tuple((s>>j)&1 for j in reversed(range(len(B)))) for s in range(self.nst)]
        self.edgelist=[(u[0]//p,idx(u),v[0]//p,idx(v)) for u,v in G.edges]

    def oracle(self,w,check=False):
        w=list(map(int,w)); L=self.L; m=self.m
        assert min(w)>=0 and m*sum(w)<-NEG//8
        vals=[np.array([0,w[i]],dtype='int64') for i in self.un]
        ladders=[]
        for rail,port in self.lads:
            T=np.full((2,2,2,2),NEG,dtype='int64'); tr={}
            for s in range(3):
                d=[None]*3; d[s]=(w[rail[0][s-1]] if s else 0,[rail[0][s-1]] if s else [])
                for j in range(1,L+1):
                    nxt=[]
                    for t in range(3):
                        ds=[a for z,a in enumerate(d) if a is not None and not(z&t)]
                        if not ds: nxt.append(None); continue
                        value,sel=max(ds,key=lambda a:a[0])
                        nxt.append((value+w[rail[j][t-1]],sel+[rail[j][t-1]]) if t else (value,sel))
                    d=nxt
                for t,a in enumerate(d):
                    if a is None: continue
                    key=(int(s==1),int(s==2),int(t==1),int(t==2))
                    T[key],tr[key]=a
            vals.append(T); ladders.append((port,tr))
        vals+=self.pair
        def combine(items):
            it=iter(items); i,sh=next(it); z=vals[i].reshape(sh)
            for i,sh in it: z=z+vals[i].reshape(sh)
            return z
        trace=[]
        for items,axis,rest,v in self.plan:
            z=combine(items)
            a,b=z.take(0,axis),z.take(1,axis)
            vals.append(np.maximum(a,b)); trace.append((b>a,rest,v))
        n=self.nst
        P={1:combine(self.last).reshape(n,n)}; mid={}
        def power(q):
            if q not in P:
                i=q//2
                z=power(i)[:,:,None]+power(q-i)[None,:,:]
                mid[q]=z.argmax(axis=1); P[q]=z.max(axis=1)
            return P[q]
        def path(q,s,t):
            if q==1: return [(s,t)]
            b=int(mid[q][s,t]); i=q//2
            return path(i,s,b)+path(q-i,b,t)
        i=m//2
        close=power(i)+power(m-i).T
        s,t=map(int,np.unravel_index(close.argmax(),close.shape)); A=int(close[s,t])
        steps=path(i,s,t)+path(m-i,t,s)
        sets=[]
        for s,t in steps:
            a=dict(zip(self.output,self.bits[s]+self.bits[t]))
            for choice,rest,v in reversed(trace):
                a[v]=int(choice[tuple(a[x] for x in rest)])
            I={v for v in self.un if a[v]}
            for port,tr in ladders: I.update(tr[tuple(a[x] for x in port)])
            sets.append(I)
        c=np.zeros(self.d,dtype='int64')
        for I in sets:
            for v in I: c[v]+=1
        assert A==sum(wi*int(ci) for wi,ci in zip(w,c))
        if check: assert all(u not in sets[a] or v not in sets[b] for a,u,b,v in self.edgelist)
        return A,c

def integerize(a):
    f=[Fraction(float(max(x,0))).limit_denominator(150000) for x in a]
    q=lcm(*(x.denominator for x in f))
    if q>10**10:
        q=10**8
        return [int(round(q*max(x,0))) for x in a],q
    return [int(q*x) for x in f],q

def optimize(T,maxit=450,sec=32):
    start=time.monotonic(); m,d=T.m,T.d
    rng=random.Random(137)
    # A full orbit is independent; every master row must be feasible.
    assert all(u!=v for a,u,b,v in T.edgelist)
    rows=[tuple(m*int(i==j) for i in range(d)) for j in range(d)]
    V=list(T.G); N=len(V)
    adj=[[] for _ in V]; ix={v:i for i,v in enumerate(V)}
    for u,v in T.G.edges:
        i,j=ix[u],ix[v]; adj[i].append(j); adj[j].append(i)
    order=list(range(N)); types=[T.idx(v) for v in V]
    for _ in range(min(200,4*d)):
        rng.shuffle(order); blocked=set(); c=[0]*d
        for i in order:
            if i not in blocked:
                c[types[i]]+=1; blocked.update(adj[i])
        rows.append(tuple(c))
    rows=list(dict.fromkeys(rows)); seen=set(rows)
    bestlo=Fraction(0); besthi=Fraction(10); witness=None
    for it in range(maxit):
        R=np.array(rows,dtype='int64')
        lp=linprog(-np.ones(d),A_ub=R,b_ub=np.ones(len(R)),bounds=(0,None),method='highs-ds')
        assert lp.success,lp.message
        w,q=integerize(lp.x)
        if sum(w)*m>=-NEG//8: w=[int(round(x*10**7)) for x in lp.x]
        A,c=T.oracle(w,check=True)
        lo=Fraction(m*sum(w),A)
        if lo>bestlo: bestlo=lo; witness=(w,A)
        active=np.flatnonzero(lp.ineqlin.marginals < -1e-10)
        lam,_=integerize(-lp.ineqlin.marginals[active])
        cov=min(sum(v*int(a) for v,a in zip(lam,col)) for col in R[active].T)
        if cov: besthi=min(besthi,Fraction(m*sum(lam),cov))
        assert besthi>=bestlo
        if besthi==bestlo or tuple(c) in seen or time.monotonic()-start>sec: break
        seen.add(tuple(c)); rows.append(tuple(c))
    return bestlo,besthi,it+1,witness
'''
(work/'engine.py').write_text(engine)
from engine import *
import networkx as nx
start=time.monotonic()
hard=json.loads((work/'hard.json').read_text())
results=[]
for h,p,S,m,k,_ in hard:
    if h!=4 or p!=2: continue
    S=tuple(map(tuple,S))
    T=Transfer(h,p,S,m,k)
    assert nx.check_planarity(T.G)[0]
    lo,hi,it,(w,A)=optimize(T,sec=13)
    results.append((h,p,S,m,k,str(lo),str(hi),w,A))
    print("trial",h,p,S,m,k,"ports",len(T.B),"orbits",T.d,"exact interval",lo,hi,
          "iterations",it,"seconds",round(time.monotonic()-start,1),flush=True)
(work/'trial.json').write_text(json.dumps(results))
```
