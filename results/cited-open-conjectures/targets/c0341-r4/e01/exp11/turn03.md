```python
from itertools import product
from fractions import Fraction as F
from math import lcm
from collections import Counter
import random,time
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import shortest_path

start=time.monotonic()
BAD=-(1<<42)

def edges(h,n):
    for x,r in product(range(n),range(h)):
        yield x,r,'H'
        if r<h-1 and (x+r)%2==0: yield x,r,'V'

def ends(e,n):
    x,r,t=e
    return (x,r), ((x+1)%n,r) if t=='H' else (x,r+1)

def templates(h,p):
    E=[e for e in edges(h,p) if all(0<r<h-1 for x,r in ends(e,p))]
    def gen(i,S,used):
        if i==len(E):
            if S: yield tuple(S)
            return
        yield from gen(i+1,S,used)
        uv=set(ends(E[i],p))
        if not uv&used: yield from gen(i+1,S+[E[i]],used|uv)
    def canon(S):
        return min(tuple(sorted(((a*x+d+b*(h%2)-(a==-1 and t=='H'))%p,
                                 h-1-r-(t=='V') if b else r,t) for x,r,t in S))
                   for a,b,d in product((1,-1),(0,1),range(0,p,2)))
    return sorted({canon(S) for S in gen(0,[],set())})

def graph(h,p,S,m,k):
    n=p*m; L=2*k-3; G=nx.Graph(); matched={}
    selected={(x+i*p,r,t) for x,r,t in S for i in range(m)}
    for e in sorted(selected):
        for s,u in enumerate(ends(e,n)):
            assert u not in matched
            matched[u]=(e,s)
        for j in range(L+1):
            G.add_edge((*e,j,0),(*e,j,1))
            if j:
                for s in (0,1): G.add_edge((*e,j-1,s),(*e,j,s))
    def port(u,v):
        x,r=u; y,q=v
        if u not in matched: return (x,r,'U',0,0)
        e,s=matched[u]
        high=((y-x)%n==1 if e[2]=='V' else q>r if r!=q else (r+x)%2==1)
        return (*e,L*int(high),s)
    for e in edges(h,n):
        if e not in selected:
            u,v=ends(e,n); G.add_edge(port(u,v),port(v,u))
    assert len(G)==n*h+2*L*len(selected) and max(dict(G.degree()).values())==3
    return G

def oddg(G,p):
    V=sorted(G); N=len(V); ix={v:i for i,v in enumerate(V)}
    R=[]; C=[]
    for u,v in G.edges:
        i,j=ix[u],ix[v]
        R.extend([i,j,i+N,j+N]); C.extend([j+N,i+N,j,i])
    B=coo_matrix((np.ones(len(R)),(R,C)),shape=(2*N,2*N)).tocsr()
    reps=np.array([i for i,v in enumerate(V) if v[0]<p])
    D=shortest_path(B,indices=reps,unweighted=True)
    return min(D[np.arange(len(reps)),reps+N])

class Transfer:
    def __init__(self,G,p,S,m,k):
        self.m=m; L=2*k-3
        V=self.V=sorted(v for v in G if v[0]<p); self.d=len(V)
        ix={v:i for i,v in enumerate(V)}
        def idx(v): return ix[(v[0]%p,*v[1:])]
        self.E=[(u[0]//p,idx(u),v[0]//p,idx(v)) for u,v in G.edges]
        inner=[]; cross=[]
        for u,v in G.edges:
            a,b=u[0]//p,v[0]//p
            if u[:3]==v[:3] and u[2]!='U': continue
            if a==b==0: inner.append((idx(u),idx(v)))
            if (a,b)==(0,1): cross.append((idx(u),idx(v)))
            if (a,b)==(1,0): cross.append((idx(v),idx(u)))
        B=sorted({u for u,v in cross}); self.n=1<<len(B)
        ghosts=list(range(-len(B),0)); self.out=tuple(ghosts+B)
        assert len(B)<=7
        self.un=[i for i,v in enumerate(V) if v[2]=='U']
        self.rails=[]; sc=[(i,) for i in self.un]
        for e in S:
            rail=[[ix[(*e,j,s)] for s in (0,1)] for j in range(L+1)]
            port=tuple(rail[0]+rail[-1]); assert port==tuple(sorted(port))
            self.rails.append((rail,port)); sc.append(port)
        pairs=inner+[(dict(zip(B,ghosts))[u],v) for u,v in cross]
        self.pair=[np.array([[0,0],[0,BAD]],dtype=np.int64)]*len(pairs)
        sc+=list(tuple(sorted(uv)) for uv in pairs)
        alive=set(range(len(sc)))
        def union(ids): return tuple(sorted(set().union(*(sc[i] for i in ids))))
        def shapes(ids,U):
            return [(i,tuple(2 if u in sc[i] else 1 for u in U)) for i in ids]
        left=set(union(alive))-set(self.out); self.plan=[]
        while left:
            buckets={v:sorted(i for i in alive if v in sc[i]) for v in left}
            v=min(left,key=lambda v:(len(union(buckets[v])),-len(buckets[v]),v))
            ids=buckets[v]; U=union(ids); rest=tuple(x for x in U if x!=v)
            self.plan.append((shapes(ids,U),U.index(v),rest,v))
            left.remove(v); alive.difference_update(ids); alive.add(len(sc)); sc.append(rest)
        assert union(alive)==self.out
        self.last=shapes(sorted(alive),self.out)
        self.bits=[tuple((s>>j)&1 for j in reversed(range(len(B)))) for s in range(self.n)]

    def mwis(self,w):
        w=list(map(int,w)); Ls=[]; vals=[np.array([0,w[i]],dtype=np.int64) for i in self.un]
        assert min(w)>=0 and self.m*sum(w)<-BAD//4
        for rail,port in self.rails:
            tab=np.full((2,2,2,2),BAD,dtype=np.int64); tr={}
            for s in (0,1,2):
                dp={s:(w[rail[0][s-1]],(rail[0][s-1],)) if s else (0,())}
                for rung in rail[1:]:
                    nxt={}
                    for t in (0,1,2):
                        elig=[z for u,z in dp.items() if not (u&t)]
                        if elig:
                            val,sel=max(elig)
                            nxt[t]=(val+w[rung[t-1]],sel+(rung[t-1],)) if t else (val,sel)
                    dp=nxt
                for t,(val,sel) in dp.items():
                    key=(int(s==1),int(s==2),int(t==1),int(t==2))
                    tab[key]=val; tr[key]=sel
            vals.append(tab); Ls.append((port,tr))
        vals+=self.pair
        def combine(items):
            it=iter(items); i,sh=next(it); z=vals[i].reshape(sh)
            for i,sh in it: z=z+vals[i].reshape(sh)
            return z
        trace=[]
        for items,axis,rest,v in self.plan:
            z=combine(items); a,b=z.take(0,axis),z.take(1,axis)
            vals.append(np.maximum(a,b)); trace.append((b>a,rest,v))
        P={1:combine(self.last).reshape(self.n,self.n)}; mid={}
        def power(q):
            if q not in P:
                i=q//2; z=power(i)[:,:,None]+power(q-i)[None,:,:]
                mid[q]=z.argmax(axis=1); P[q]=z.max(axis=1)
            return P[q]
        def path(q,s,t):
            if q==1: return [(s,t)]
            b=int(mid[q][s,t]); i=q//2
            return path(i,s,b)+path(q-i,b,t)
        m=self.m; i=m//2; z=power(i)+power(m-i).T
        s,t=map(int,np.unravel_index(z.argmax(),z.shape)); A=int(z[s,t])
        sets=[]; c=np.zeros(self.d,dtype=np.int64)
        for s,t in path(i,s,t)+path(m-i,t,s):
            a=dict(zip(self.out,self.bits[s]+self.bits[t]))
            for choice,rest,v in reversed(trace): a[v]=int(choice[tuple(a[x] for x in rest)])
            I={v for v in self.un if a[v]}
            for port,tr in Ls: I.update(tr[tuple(a[x] for x in port)])
            sets.append(I)
            for v in I: c[v]+=1
        assert A==sum(wi*int(ci) for wi,ci in zip(w,c))
        assert all(u not in sets[a] or v not in sets[b] for a,u,b,v in self.E)
        return A,tuple(map(int,c))

def intvec(a):
    fs=[F(float(max(x,0))).limit_denominator(25000) for x in a]
    q=lcm(*(x.denominator for x in fs))
    if q>10**8: return [int(round(max(x,0)*10**7)) for x in a]
    return [int(q*x) for x in fs]

def optimize(T,sec):
    m,d=T.m,T.d; tic=time.monotonic(); rng=random.Random(137)
    assert all(u!=v for a,u,b,v in T.E)
    rows=[tuple(m*int(i==j) for i in range(d)) for j in range(d)]
    order=list(range(d*m)); adj=[[] for _ in order]
    for a,u,b,v in T.E:
        i=a*d+u; j=b*d+v; adj[i].append(j); adj[j].append(i)
    for _ in range(6*d):
        rng.shuffle(order); blocked=set(); c=[0]*d
        for i in order:
            if i not in blocked: c[i%d]+=1; blocked.update(adj[i])
        rows.append(tuple(c))
    rows=list(dict.fromkeys(rows)); seen=set(rows)
    lo=F(0); hi=F(d); witness=None
    for it in range(800):
        R=np.array(rows)
        lp=linprog(-np.ones(d),A_ub=R,b_ub=np.ones(len(R)),bounds=(0,None),method='highs-ds')
        assert lp.success
        active=np.flatnonzero(lp.ineqlin.marginals < -1e-10)
        lam=intvec(-lp.ineqlin.marginals[active])
        cov=min(sum(v*int(a) for v,a in zip(lam,col)) for col in R[active].T)
        if cov: hi=min(hi,F(m*sum(lam),cov))
        w=intvec(lp.x); A,c=T.mwis(w); lb=F(m*sum(w),A)
        if lb>lo: lo=lb; witness=(w,A)
        assert lo<=hi
        if lo==hi or c in seen or time.monotonic()-tic>sec: break
        rows.append(c); seen.add(c)
    return lo,hi,it+1,witness

record={}; results=Counter()
for h,p,m,ks,cap in [(4,2,5,(2,3,4),4),(5,2,5,(2,3,4),12),
                       (4,4,3,(2,3),15),(6,2,4,(3,4),12),(5,4,3,(3,),12)]:
    Ts=templates(h,p)
    if len(Ts)>cap: Ts=random.Random(3107).sample(Ts,cap)
    for k,S in product(ks,Ts):
        if time.monotonic()-start>258: break
        G=graph(h,p,S,m,k); assert nx.check_planarity(G)[0]
        g=oddg(G,p)
        if g!=2*k+3: results['other girth']+=1; continue
        T=Transfer(G,p,S,m,k)
        lo,hi,it,(w,A)=optimize(T,6 if h<=5 else 8)
        key=(h,p,m,k); results[key,'exact' if lo==hi else 'interval']+=1
        if key not in record or lo>record[key][0]:
            record[key]=(lo,hi,S,w,A)
        print((h,p,m,k),S,str(lo),str(hi),it,flush=True)
        if (2*k+1)*A<k*m*sum(w):
            print("STRICT",S,T.V,w,A,m*sum(w),flush=True)
            raise SystemExit
    if time.monotonic()-start>258: break
print("COUNTS",dict(results))
for key,(lo,hi,S,w,A) in record.items():
    print("BEST",key,S,str(lo),str(hi),"w",w,"A",A,"W",key[2]*sum(w))
```
