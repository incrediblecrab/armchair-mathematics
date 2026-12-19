```python
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

# Seven-vertex remainder, 191 edges. Exploit MAXIMALITY of the chosen
# pentagon during reconstruction. For every (13,12) edge xy of the
# distinguished pentagon and each t outside N(x) U N(y), simultaneously
# bound the largest degrees of t's contacts on its two sides.
start = monotonic()
target = 191

def skeletons():
    for n0,n1 in product(range(1,12),range(1,13)):
        for n2,n3,n4 in product(range(1,13-n0),range(1,8),range(1,14-n1)):
            n=(n0,n1,n2,n3,n4)
            if any(n[i]+n[(i+2)%5]>13 for i in range(5)): continue
            h=32-sum(n)
            for z in range(8-n3):
                S=64-h-z
                if S<57:continue  # Turn 15 excluded S<=56 for all 107 T types.
                q=7-n3-z
                for b in range(q+1):
                    for e in range(q-b+1):
                        s=(13-n1-n4,12-n0-n2,b,e,q-b-e)
                        d=tuple(s[i]+n[(i-1)%5]+n[(i+1)%5] for i in range(5))
                        if max(d)>13 or any(d[i]==d[(i+1)%5]==13 for i in range(5)):continue
                        if any((tuple(d[(i+u*j)%5] for j in range(5)),
                                tuple(n[(i+u*j)%5] for j in range(5)))<(d,n)
                               for i in range(5) for u in (-1,1)
                               if d[i]==13 and d[(i+u)%5]==12):continue
                        a=(-1,)*z+tuple(i for i in range(5) for _ in range(s[i]))
                        assert sum(d)==S and len(a)==h
                        caps=[]
                        for t in a:
                            adj=sum(n[i]-1 for i in range(5) if t<0 or (i-t)%5 not in (1,4))
                            adj+=(t>=0)+h-(s[t] if t>=0 else 1)
                            caps.append(min(adj,12 if t>=0 and d[t]==13 else 13))
                        allcap=[d[i] for i in range(5) for _ in range(n[i])]+caps
                        kmax=min(13,allcap.count(13))
                        if sum(allcap)-allcap.count(13)+kmax<382:continue
                        if max(3,n3+max(s[2],s[4])-1)*(61-S)>2+kmax:continue
                        yield d,n,a,tuple(caps)

class F:
    def __init__(self):
        self.cl=[[1]];self.n=1;self.cache={}
    def var(self):
        self.n+=1;return self.n
    def add(self,*l):
        if 1 in l:return
        s=set(l);s.discard(-1)
        if not any(-v in s for v in s):self.cl.append(sorted(s))
    def both(self,x,y):
        if -1 in (x,y) or x==-y:return -1
        if x==1 or x==y:return y
        if y==1:return x
        k=(min(x,y),max(x,y))
        if k not in self.cache:
            v=self.var();self.cache[k]=v
            self.cl.extend(([-v,x],[-v,y],[v,-x,-y]))
        return self.cache[k]
    def amo(self,l,k):
        k-=l.count(1);l=[v for v in l if abs(v)>1]
        if k<0:self.add()
        elif k==0:self.cl.extend([-x] for x in l)
        elif k<len(l):
            e=CardEnc.atmost(l,k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,e.nv);self.cl.extend(e.clauses)
    def lex(self,a,b):
        pre=1
        for x,y in zip(a,b):
            if x!=y:
                self.add(-pre,-x,y)
                pre=self.both(self.both(pre,-self.both(x,-y)),-self.both(-x,y))
    def thresholds(self,ls,cap):
        fixed=ls.count(1);v=[x for x in ls if abs(x)>1]
        def rec(v):
            if not v:return [1]
            if len(v)==1:return [1,v[0]]
            k=len(v)//2;a,b=rec(v[:k]),rec(v[k:])
            z=[1]+[self.var() for i in range(min(len(v),max(0,cap+1-fixed)))]
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    if 0<i+j<len(z):self.add(-x,-y,z[i+j])
                    if i+j+1<len(z):
                        self.add(a[i+1] if i+1<len(a) else -1,
                                 b[j+1] if j+1<len(b) else -1,-z[i+j+1])
            return z
        ans=([1]*fixed+rec(v)+[-1]*15)[:15]
        self.add(-ans[cap+1])
        return ans

def build(sk):
    d,n,a,b=sk;S=sum(d);c=F()
    E=[[-1]*32 for _ in range(32)]
    def ed(x,y,v):E[x][y]=E[y][x]=v
    core=[];cl=[];groups=[];bits=[]
    for i,ni in enumerate(n):
        k=len(cl);core.append(k);groups.append(range(k,k+ni));cl.extend([i]*ni)
    base=len(cl);ex=range(base,32)
    for x,y in combinations(ex,2):
        if a[x-base]<0 or a[x-base]!=a[y-base]:
            v=c.var();bits.append(v);ed(x,y,v)
    for x,i in enumerate(cl):
        for y,t in zip(ex,a):
            if x in core:v=1 if t==i else -1
            elif t>=0 and (t-i)%5 in (1,4):v=-1
            else:v=c.var();bits.append(v)
            ed(x,y,v)
    for i in range(5):
        for x in groups[i]:
            for y in groups[(i+1)%5]:
                cm=[c.both(E[x][z],E[y][z]) for z in ex if -1 not in (E[x][z],E[y][z])]
                if not cm:ed(x,y,1)
                elif 1 not in cm:
                    v=c.var();ed(x,y,v);c.add(v,*cm)
                    for z in cm:c.add(-v,-z)
    assert all(abs(v)==1 for x in core for v in E[x])
    for y in ex:
        for x in range(y):
            for z in range(y+1,32):c.add(-E[x][y],-E[x][z],-E[y][z])
            if E[x][y]!=1 and not any(u==v==1 for u,v in zip(E[x],E[y])):
                c.add(E[x][y],*(c.both(u,v) for u,v in zip(E[x],E[y]) if -1 not in (u,v)))
    for g in groups:
        for x,y in zip(g[1:],g[2:]):c.lex(E[x][base:],E[y][base:])
    for x in range(base,31):
        if a[x-base]==a[x+1-base]:c.lex(E[x][:base],E[x+1][:base])
    for i in range(5):
        g=[*groups[i],*groups[(i+2)%5]]
        if len(g)>=12:
            for x in ex:
                if len(g)==13:c.add(*(E[x][j] for j in g))
                for y in range(x+1,32):
                    if E[x][y]==1:continue
                    for sub in combinations(g,12):
                        c.add(E[x][y],*(E[t][j] for t in (x,y) for j in sub))
    caps=[min(k,32-r.count(-1)) for k,r in zip([d[i] for i in cl]+list(b),E)]
    D=[c.thresholds(row,k) for k,row in zip(caps,E)]
    hi=[r[13] for r in D];c.amo(hi,13)
    for i,j in combinations(range(32),2):c.add(-hi[i],-hi[j],-E[i][j])
    # Exactly 191, not >=191. The already catalogued denser models do
    # not have to be generated and blocked again.
    slack=[-D[i][j] for i,k in enumerate(caps) for j in range(1,k+1)]
    budget=sum(caps)-382
    c.amo(slack,budget);c.amo([-v for v in slack],len(slack)-budget)
    for x,y in combinations(core,2):
        if E[x][y]!=1 or sorted((E[x].count(1),E[y].count(1)))!=[12,13]:continue
        side1=[j for j in range(32) if E[x][j]==1 and j!=y]
        side2=[j for j in range(32) if E[y][j]==1 and j!=x]
        for t in range(32):
            if t in (x,y) or E[x][t]==1 or E[y][t]==1:continue
            ds=[]
            for side in (side1,side2):
                r=[1]
                for k in range(1,14):
                    opts=[c.both(E[t][j],D[j][k]) for j in side if E[t][j]!=-1 and D[j][k]!=-1]
                    if not opts:r.append(-1)
                    elif 1 in opts:r.append(1)
                    elif len(opts)==1:r.append(opts[0])
                    else:
                        v=c.var();r.append(v)
                        for z in opts:c.add(-z,v)
                        c.add(-v,r[-2])
                ds.append(r)
            for p in range(1,14):
                if ds[0][p]==-1:continue
                for q in range(1,14):
                    k=S-24-p-q
                    if k<=13:c.add(-ds[0][p],-ds[1][q],-D[t][max(k,0)])
    return c,E,bits,D

def indices(s):
    while s:
        b=s&-s;s-=b;yield b.bit_length()-1

def quotient(B):
    co=Counter(B);rs=list(co);re=[B.index(r) for r in rs]
    adj=tuple(sum(((r>>j)&1)<<i for i,j in enumerate(re)) for r in rs)
    return tuple(co.values()),adj,rs

def badclique(w,A):
    def f(s,k,t):
        if k<=0:return t
        n=sum(w[i] for i in indices(s))
        while n>=k:
            b=s&-s;s-=b;i=b.bit_length()-1
            z=f(s&~A[i],k-w[i],t|b)
            if z:return z
            n-=w[i]
        return 0
    return f((1<<len(w))-1,14,0)

def canon(w,A):
    groups={}
    for i,wi in enumerate(w):groups.setdefault((wi,A[i].bit_count()),[]).append(i)
    def f(part):
        while True:
            masks=[sum(1<<j for j in v) for v in part];out=[]
            for cell in part:
                if len(cell)==1:out.append(cell);continue
                d={}
                for i in cell:d.setdefault(tuple((A[i]&m).bit_count() for m in masks),[]).append(i)
                out.extend(d[k] for k in sorted(d))
            if len(out)==len(part):break
            part=out
        choices=[(len(v),j) for j,v in enumerate(part) if len(v)>1]
        if not choices:
            p=[v[0] for v in part]
            return tuple(w[i] for i in p),sum(((A[j]>>i)&1)<<b for b,(i,j) in enumerate(combinations(p,2)))
        _,j=min(choices);v=part[j]
        return min(f(part[:j]+[[i],[x for x in v if x!=i]]+part[j+1:]) for i in v)
    return f([groups[k] for k in sorted(groups)])

def higher(B,ds,S):
    for x,dx in enumerate(ds):
        if dx!=13:continue
        for y in indices(B[x]):
            if ds[y]!=12:continue
            for t in indices(((1<<32)-1) & ~(B[x]|B[y])):
                u=max(indices(B[x]&B[t]),key=ds.__getitem__)
                v=max(indices(B[y]&B[t]),key=ds.__getitem__)
                if 25+ds[t]+ds[u]+ds[v]>S:return (x,y,v,t,u)
    return None

P=sorted(skeletons(),key=lambda sk:(-sum(sk[0]),sk))
totals=Counter(sum(sk[0]) for sk in P)
print("191-edge candidates by maximum anchored pentagon sum",sorted(totals.items(),reverse=True),flush=True)
catalog=set(); finished=Counter(); models=Counter(); run=Counter(); marked=None
for ix,sk in enumerate(P):
    if monotonic()-start>264:break
    S=sum(sk[0]);c,E,bits,D=build(sk)
    with Solver(name='cadical195',bootstrap_with=c.cl) as sol:
        while monotonic()-start<265:
            sol.conf_budget(18000)
            res=sol.solve_limited()
            if res is None:continue
            if res is False:finished[S]+=1;break
            m=set(sol.get_model())
            B=tuple(sum(1<<j for j,x in enumerate(row) if x in m) for row in E)
            ds=[r.bit_count() for r in B]
            assert sum(ds)==382 and max(ds)==13
            assert all(D[i][ds[i]] in m and D[i][ds[i]+1] not in m for i in range(32))
            cyc=higher(B,ds,S)
            if cyc is not None:
                # Any model preserving these five blue edges AND these
                # minimum degrees still has a strictly better anchored cycle.
                # The degree-12 neighbor stays exactly 12 by unmarkedness.
                sol.add_clause([-E[i][j] for i,j in zip(cyc,cyc[1:]+cyc[:1])]
                               +[-D[i][ds[i]] for i in cyc])
                run['larger cycle cuts']+=1;continue
            w,A,rs=quotient(B);I=badclique(w,A)
            if I:
                bad={rs[i] for i in indices(I)}
                g=[i for i in range(32) if B[i] in bad][:14]
                sol.add_clause([E[i][j] for i,j in combinations(g,2)])
                run['red clique cuts']+=1;continue
            K=canon(w,A)
            if K not in catalog:
                assert all((not(B[i]&B[j]) and min(ds[i],ds[j])<13)
                           if B[i]>>j&1 else B[i]&B[j] for i,j in combinations(range(32),2))
                catalog.add(K);models[S]+=1
            run['valid reconstructions']+=1
            sol.add_clause([-v if v in m else v for v in bits])
        else:marked=(ix,sk)
    if finished[S]==totals[S] or (ix+1)%400==0:
        print("visited",ix+1,"S",S,"finished",finished[S],"of",totals[S],
              "distinct by actual maximum",sorted(models.items(),reverse=True),
              "elapsed",round(monotonic()-start,1),flush=True)
print("191-edge structural pass","EXHAUSTED" if sum(finished.values())==len(P) else "PARTIAL",
      "finished",dict(finished),"remaining",dict(totals-finished),"interrupted",marked,
      "new counts",dict(models),"solver-model totals",dict(run),flush=True)
lines=[" ".join(map(str,w))+":"+format(mask,"x")+"\n" for w,mask in sorted(catalog)]
print("catalog of visited 191-edge graphs:",len(catalog),"quotient sizes",
      sorted(Counter(len(w) for w,m in catalog).items()),
      "sha256",sha256("".join(lines).encode()).hexdigest(),
      "unordered only; not counterexamples",flush=True)
```
