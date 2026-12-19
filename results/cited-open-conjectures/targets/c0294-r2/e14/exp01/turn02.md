```python
from pathlib import Path
work = Path("/tmp/fivepartite-w16-wqdfatiq")
src = r'''
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from hashlib import sha256
import time, json
from pathlib import Path

root = Path(__file__).parent
V = range(15)
bounds = ((0,1,6),(0,3,3),(0,5,0),(1,1,2),(1,2,0))
def parts(n,hi=15):
    if n==0:
        yield ()
    for k in range(min(n,hi),2,-1):
        for p in parts(n-k,k):
            yield (k,)+p
shapes = [p for p in parts(15) if len(p)>1]

@lru_cache(None)
def necklaces(n):
    def canonical(w):
        return min(w[i:]+w[:i] for i in range(len(w)))
    ws = {(0,)*n,(1,)*n}
    for t in (1,2):
        for lens in product(range(n),repeat=t):
            if sum(lens)!=n-t: continue
            for bs in product(*(range(d+1) for d in lens)):
                w = sum(((2,)+(1,)*b+(0,)*(d-b) for d,b in zip(lens,bs)),())
                ws.add(canonical(w))
    return sorted(ws)
def rolewords(shape):
    def rec(i,left,old,seq):
        if i==len(shape):
            if not left and 1<=seq.count(0)<=6: yield seq
            return
        for w in necklaces(shape[i]):
            t=w.count(2)
            if t>left or (i and shape[i]==shape[i-1] and w<old): continue
            if seq.count(0)+w.count(0)>6: continue
            yield from rec(i+1,left-t,w,seq+w)
    yield from rec(0,2,(),())
def factorshape(s):
    seen=set()
    lens=[]
    for i in range(len(s)):
        if i in seen: continue
        j=i; k=0
        while j not in seen:
            seen.add(j); k+=1; j=s[j]
        lens.append(k)
    return tuple(sorted(lens,reverse=True))

class Base:
    def __init__(self,shape):
        self.shape=shape
        self.pool=p=IDPool()
        self.cn=cn=[]
        self.arc=d={(i,j):p.id(('arc',i,j)) for i in V for j in V if i!=j}
        edges=list(combinations(V,2))
        e={(i,j):p.id(('abs',i,j)) for i,j in edges}
        for i,j in edges: e[j,i]=e[i,j]
        self.abs=e
        for i,j in edges:
            a,b,c=d[i,j],d[j,i],e[i,j]
            cn.extend(([a,b,c],[-a,-b],[-a,-c],[-b,-c]))
        for i,j,k in combinations(V,3):
            a,b,c=e[i,j],e[i,k],e[j,k]
            cn.extend(([-a,-b,c],[-a,-c,b],[-b,-c,a]))
        for i in V:
            cn.extend(CardEnc.equals([e[i,j] for j in V if i!=j],2,vpool=p).clauses)
        s=[]
        for n in shape:
            start=len(s)
            s.extend(list(range(start+1,start+n))+[start])
        self.s=s
        for i in V: cn.append([d[i,s[i]]])
        self.flags=flags={h:[] for h in (3,4,5)}
        for i in V:
            relax={h:p.id() for h in flags}
            for h in flags: flags[h].append(relax[h])
            cn.extend(([-relax[3],relax[4]],[-relax[4],relax[5]]))
            for arr in ([d[i,j] for j in V if j!=i],[d[j,i] for j in V if j!=i]):
                # cur[k] true certifies at least k true literals in this prefix.
                prev={}
                for j,x in enumerate(arr):
                    cur={}
                    for k in range(1,min(5,j+1)+1):
                        z=p.id(); cur[k]=z
                        stem=[-z]+([prev[k]] if k in prev else [])
                        cn.append(stem+[x])
                        if k>1: cn.append(stem+[prev[k-1]])
                    prev=cur
                cn.append([prev[2]])
                for h in flags: cn.append([relax[h],prev[h]])
        # One selector must witness a dominated lower-bound list.
        sele=[p.id() for _ in bounds]
        cn.append(sele)
        self.sele=sele
        for g,(a,b,c) in zip(sele,bounds):
            for h,cap in zip((3,4,5),(a,a+b,a+b+c)):
                cs=CardEnc.atmost(flags[h],cap,vpool=p).clauses
                cn.extend(cl+[-g] for cl in cs)
        self.ex=Counter()
        for k in range(2,5):
            for inds in combinations(V,k):
                for pp in permutations(inds):
                    if any(i==j for i,j in zip(inds,pp)): continue
                    arcs=[(i,s[j]) for i,j in zip(inds,pp)]
                    if any(i==j or s[j]==i for i,j in arcs): continue
                    sp=s.copy()
                    for i,j in arcs: sp[i]=j
                    ns=factorshape(sp)
                    if ns[-1]<3 or (len(ns),tuple(-a for a in ns)) >= (len(shape),tuple(-a for a in shape)): continue
                    cn.append([-d[i,j] for i,j in arcs])
                    self.ex[k]+=1
    def units(self,word):
        return [[-self.arc[i,j]] for i in V if word[i]==0 for j in V if word[j]==1]
    def decode(self,model):
        pos=set(x for x in model if x>0)
        return [sum(1<<j for j in V if i!=j and self.arc[i,j] in pos) for i in V]

def ham(rows):
    # DP states: possible last vertices of a path from 0 on precisely mask.
    end=[0]*(1<<15)
    end[1]=1
    for m in range(1,1<<15,2):
        tails=end[m]
        while tails:
            bit=tails&-tails; tails-=bit
            nxt=rows[bit.bit_length()-1]&~m
            while nxt:
                b=nxt&-nxt; nxt-=b
                end[m|b]|=b
    return (end[-1]&sum(1<<i for i in V if rows[i]&1)).bit_count()

def replay(cn,proof):
    digest=sha256()
    adds=0
    with Solver(name='m22',bootstrap_with=cn) as ck:
        for line in proof:
            if line.startswith('d '): continue
            z=list(map(int,line.split()))
            assert z[-1]==0
            cl=z[:-1]
            ok,_=ck.propagate(assumptions=[-x for x in cl])
            if ok: raise ValueError(('not RUP',adds,line))
            ck.add_clause(cl)
            digest.update((line+'\n').encode())
            adds+=1
            if not cl: return adds,digest.hexdigest()
        # Some solvers omit the final empty clause after a root conflict.
        ok,_=ck.propagate()
        if ok: raise ValueError(('no empty clause',adds))
        digest.update(b'0\n')
        return adds+1,digest.hexdigest()

def trial(base,word,budget=5000,check=True):
    cn=base.cn+base.units(word)
    t=time.monotonic()
    with Solver(name='g4',bootstrap_with=cn,with_proof=check) as sol:
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        stats=sol.accum_stats()
        proof=sol.get_proof() if check and ans is False else None
        rows=base.decode(sol.get_model()) if ans is True else None
    rt=time.monotonic()-t
    verified=replay(cn,proof) if proof is not None else None
    return ans,stats['conflicts'],round(rt,3),round(time.monotonic()-t-rt,3),verified,rows
'''
(work/"local.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from local import *
allwords={p:list(rolewords(p)) for p in shapes}
print("canonical shape/word counts:",[(p,len(ws)) for p,ws in allwords.items()],flush=True)
for p in [(12,3),(8,7),(5,5,5),(3,3,3,3,3)]:
    base=Base(p)
    ws=allwords[p]
    print("shape",p,"clauses",len(base.cn),"exchanges",base.ex,flush=True)
    for j in (0,len(ws)//3,2*len(ws)//3,len(ws)-1):
        res=trial(base,ws[j],budget=3000)
        print(j,ws[j].count(0),res[:5],"model/check:",(res[5],ham(res[5])) if res[5] else None,flush=True)
```
