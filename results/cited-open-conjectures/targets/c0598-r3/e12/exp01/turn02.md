```python
src = r'''
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
import time, json, networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

atlas=nx.graph_atlas_g()

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def paths6(g):
    def rec(path,free):
        if len(path)==6:
            if path[0]<path[-1]: yield tuple(path)
            return
        v=path[-1]
        for w in bits(free & g[v]):
            yield from rec(path+[w],free & ~g[v])
    for v in range(len(g)):
        yield from rec([v],((1<<len(g))-1)^(1<<v))

def profiles(a,b):
    def options(k,other):
        return [g for g in atlas if len(g)==k and max(dict(g.degree()).values())+other+1<=7]
    budget=8*(a+b)-2*a*b-24
    for f,h in product(options(a,b), options(b,a)):
        if 2*(len(f.edges)+len(h.edges))<=budget:
            yield f,h

@lru_cache(None)
def orbits(g6):
    g=nx.from_graph6_bytes(g6)
    aut=nx.algorithms.isomorphism.GraphMatcher(g,g)
    unseen=set(g); reps=[]
    maps=list(aut.isomorphisms_iter())
    while unseen:
        v=max(unseen,key=lambda x:(g.degree(x),-x))
        reps.append(v); unseen-={p[v] for p in maps}
    return reps

class Local:
    # A hole plus the entire root and its private representatives.
    # If H already contains a private vertex for i, take it as the representative.
    def __init__(self,a,b,t):
        d=a+b; self.a=a;self.d=d;self.t=t
        n=2*d+t; self.n=n
        self.s=Solver(name='g4'); s=self.s; vp=IDPool()
        self.e=e={ij:vp.id(ij) for ij in combinations(range(n),2)}
        def E(i,j): return e[min(i,j),max(i,j)]
        def atmost(ls,k):
            if len(ls)>k:
                for c in CardEnc.atmost(ls,k,vpool=vp,encoding=EncType.seqcounter).clauses:
                    s.add_clause(c)
        fix={}
        def unit(i,j,pos):
            x=E(i,j); s.add_clause([x if pos else -x]); fix[x]=pos
        H=range(d,d+t); P=range(d+t,n)
        intra=[(i,j) for i,j in combinations(range(d),2) if (i<a)==(j<a)]
        self.intra=intra
        for i in range(a):
            for j in range(a,d): unit(i,j,True)
        for u,v in combinations(H,2): unit(u,v,(v-u in (1,t-1)))
        for u in H: s.add_clause([E(i,u) for i in range(d)])
        for i,p in enumerate(P):
            priv=[]
            for j in range(d):
                if i!=j: unit(j,p,False)
            for u in H:
                q=vp.id(); priv.append(q)
                ls=[E(i,u)]+[-E(j,u) for j in range(d) if j!=i]
                for l in ls:s.add_clause([-q,l])
                s.add_clause([q]+[-l for l in ls])
            active=E(i,p)
            s.add_clause(priv+[active])
            for q in priv:s.add_clause([-active,-q])
            for v in range(d,n):
                if v!=p:s.add_clause([active,-E(p,v)])
        for v in range(n):
            ls=[E(u,v) for u in range(n) if u!=v]
            atmost([x for x in ls if x not in fix],7-sum(fix.get(x,False) for x in ls))
        budget=8*d-2*a*b-24
        atmost([E(i,j) for i,j in intra]*2+[E(i,u) for i in range(d) for u in H],budget+t)
        self.fix=fix
        self.visits=0;self.cuts=0

    def test(self,f,h,i,j,deadline):
        a,d,t=self.a,self.d,self.t; e=self.e
        asm=[]
        for u,v in self.intra:
            pos=(f.has_edge(u,v) if u<a else h.has_edge(u-a,v-a))
            asm.append(e[u,v] if pos else -e[u,v])
        asm.extend(-e[z,x] for z in (i,a+j) for x in range(d,d+t))
        while time.monotonic()<deadline:
            self.s.conf_budget(2000)
            sat=self.s.solve_limited(assumptions=asm)
            if sat is None:continue
            if not sat:return False
            self.visits+=1
            model=self.s.get_model(); g=[0]*self.n
            for (u,v),x in e.items():
                if model[x-1]>0:
                    g[u]|=1<<v;g[v]|=1<<u
            count=0
            for path in paths6(g):
                cl=[]
                for l,r in combinations(range(6),2):
                    u,v=sorted((path[l],path[r])); x=e[u,v]
                    if x not in self.fix: cl.append(-x if r==l+1 else x)
                self.s.add_clause(cl);count+=1
                if count>=350:break
            self.cuts+=count
            if count==0:return True
        return None

def code(g): return nx.to_graph6_bytes(g,header=False).strip()

def scan(a,b,seconds=60):
    engines={t:Local(a,b,t) for t in (4,5,6)}
    start=time.monotonic(); ledger={}; failed=Counter()
    for f,h in profiles(a,b):
        fg,hg=code(f),code(h); name=(fg+b'/'+hg).decode()
        pairs=list(product(orbits(fg),orbits(hg)))
        dead=False;record=[]
        for i,j in pairs:
            for t,eng in engines.items():
                ok=eng.test(f,h,i,j,start+seconds)
                if ok is None:break
                if ok:break
            if ok is None:break
            record.append([i,j,t if ok else 0])
            if not ok:
                failed[i,j]+=1; dead=True;break
        ledger[name]=[record,'excluded' if dead else ('pass' if len(record)==len(pairs) else 'incomplete')]
        if time.monotonic()>=start+seconds:break
    with open(f'rect_local_{a}_{b}.json','w') as out:json.dump(ledger,out)
    print((a,b),Counter(v[1] for v in ledger.values()),'of',sum(1 for _ in profiles(a,b)),
          'pair tests',sum(len(v[0]) for v in ledger.values()),'by hole (model visits,path cuts)',
          [(t,e.visits,e.cuts) for t,e in engines.items()],flush=True)
    for eng in engines.values():eng.s.delete()
'''
with open('rect_local.py','w') as fp: fp.write(src)
exec(src)
for a,b in [(4,5),(3,6),(2,3),(3,3)]:
    scan(a,b,65)
```
