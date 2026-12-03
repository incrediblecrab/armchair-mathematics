```python
from pathlib import Path
src = r'''
from itertools import combinations
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Solver

def pair_dfa():
    w = np.zeros((924,12), np.int8)
    for h,s in enumerate(combinations(range(12),6)):
        w[h,list(s)] = 1
    p = np.array(list(combinations(range(12),7)))[:,[0,6,1,5,2,4,3]]
    i,j = np.minimum(p[:,:-1],p[:,1:]),np.maximum(p[:,:-1],p[:,1:])
    trie = [{}]
    for cut in range(13):
        b = np.where((i<cut)&(cut<=j),w[:,j]>=w[:,i],w[:,i]>=w[:,j])
        for h in np.flatnonzero(~b.all(axis=2).any(axis=1)):
            u = 0
            for k in w[h,:cut].tolist()+[2]+w[h,cut:].tolist():
                if k not in trie[u]:
                    trie[u][k] = len(trie)
                    trie.append({})
                u = trie[u][k]
    ids,canon,T = {},{},[]
    for u in reversed(range(len(trie))):
        key = tuple(canon[trie[u][k]] if k in trie[u] else -1 for k in range(3))
        if key not in ids:
            ids[key] = len(T)
            T.append(key)
        canon[u] = ids[key]
    return T,canon[0],ids[(-1,-1,-1)]

class Formula:
    def __init__(self):
        self.nv,self.cnf = 0,[]
    def var(self):
        self.nv += 1
        return self.nv
    def unary(self,lits,cap):
        if len(lits)<=1: return lits
        mid=len(lits)//2
        a=self.unary(lits[:mid],cap); b=self.unary(lits[mid:],cap)
        c=[self.var() for _ in range(min(cap,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(min(len(b),cap-i)+1):
                k=i+j
                if k:
                    self.cnf.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[c[k-1]])
                if k<len(c):
                    self.cnf.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-c[k]])
        return c

class Search(Formula):
    def __init__(self):
        super().__init__()
        n=27
        add=self.cnf.append
        ij=list(combinations(range(n),2))
        E=self.E={(i,j):self.var() for i,j in ij}
        self.ij=ij
        def edge(i,j): return E[min(i,j),max(i,j)]

        # Two red two-edge increasing paths with the same middle vertex
        # and a red edge between their outer ends are precisely an MC5.
        two={(i,j):self.var() for i,j in ij if i+1<j}
        for i,h,j in combinations(range(n),3):
            add([-E[i,h],-E[h,j],two[i,j]])
            if h-i>=2 and j-h>=2:
                add([-two[i,h],-two[h,j],-E[i,j]])

        # Follow a standard alternating path from the outside inward.
        prev={p:-e for p,e in E.items()}
        for length in range(2,7):  # number of path edges, not vertices
            cur={}
            for v in range(n):
                line=([(u,v) for u in range(v)] if length%2==0 else
                      [(v,u) for u in range(n-1,v,-1)])
                seen=None
                for p in line:
                    if seen is not None:
                        clause=[-seen,E[p]]
                        if length<6:
                            cur[p]=self.var()
                            clause.append(cur[p])
                        add(clause)
                    if p in prev:
                        if seen is None:
                            seen=prev[p]
                        else:
                            x=self.var()
                            add([-seen,x]);add([-prev[p],x]);seen=x
            prev=cur

        # Exact blue-degree counters. The edge-count branch is specified
        # by sum_v (blue_degree(v)-8) = 24-2q.
        D=[self.unary([-edge(i,j) for j in range(n) if i!=j],26) for i in range(n)]
        for d in D: add([d[7]])
        self.sat=[-d[8] for d in D]
        self.ns=self.unary(self.sat,27)
        excess=[x for d in D for x in d[8:]]
        self.ex=self.unary(excess,25)

        # 0,1,2 ranks; 3 chosen anchor; 4 nonneighbour. Physical labels
        # never move. Select the first saturated vertex; its position is free.
        L=self.L=[[self.var() for _ in range(5)] for _ in range(n)]
        seen=[self.var() for _ in range(n)]
        for i,r in enumerate(L):
            add(r)
            for x,y in combinations(r,2): add([-x,-y])
            add([-r[3],seen[i]])
            add([-r[3],self.sat[i]])
            add([-self.sat[i],seen[i]])
            if i:
                add([-seen[i-1],seen[i]])
                add([-seen[i-1],-r[3]])
                add([-seen[i],seen[i-1],r[3]])
            else:
                add([-seen[i],r[3]])
        add([seen[-1]])
        for i,j in ij:
            e=E[i,j]
            for u,v in ((i,j),(j,i)):
                add([-L[u][3],-L[v][4],-e])
                add([-L[u][3],L[v][4],e])
            for a in range(3):
                for b in range(3):
                    cl=[-e,-L[i][a],-L[j][b]]
                    if a==b: add(cl)
                    elif a>b:
                        add(cl+[-seen[i]]); add(cl+[seen[j]])
                    else:
                        add(cl+[seen[i],-seen[j]])

        T,root,leaf=pair_dfa()
        for a,b in combinations(range(3),2):
            def step(u,k):
                if k==a: return T[u][0]
                if k==b: return T[u][1]
                if k==3: return T[u][2]
                return u
            dom=[{root}]
            for _ in range(n):
                dom.append({t for u in dom[-1] for k in range(5) if (t:=step(u,k))>=0})
            dom[n]&={leaf}
            for h in reversed(range(n)):
                dom[h]={u for u in dom[h] if any(step(u,k) in dom[h+1] for k in range(5))}
            z=[{u:self.var() for u in sorted(d)} for d in dom]
            add([z[0][root]])
            for h in range(n):
                for u,x in z[h].items():
                    for k in range(5):
                        cl=[-x,-L[h][k]]
                        t=step(u,k)
                        if t in z[h+1]: cl.append(z[h+1][t])
                        add(cl)
        word=list(map(int,"576766788800011122233344545"))
        self.phase=[e if (word[i]-word[j])%9 not in (0,1,8) else -e
                    for (i,j),e in E.items()]

    def branch(self,q):
        d=24-2*q
        return ([self.ex[d-1]] if d else [])+[-self.ex[d],self.ns[2+2*q]]

    def check(self,model):
        pos=set(x for x in model if x>0)
        red={(i,j) for (i,j),e in self.E.items() if e in pos}
        M=sum((a,b) in red and (b,c) in red and (c,d) in red and
              (d,e) in red and (a,e) in red for a,b,c,d,e in combinations(range(27),5))
        A=sum((a,g) not in red and (b,g) not in red and (b,f) not in red and
              (c,f) not in red and (c,e) not in red and (d,e) not in red
              for a,b,c,d,e,f,g in combinations(range(27),7))
        mask=sum(1<<h for h,p in enumerate(self.ij) if p in red)
        print("MODEL lex-pair bit0 red mask",hex(mask),"red edges",len(red),
              "MC5",M,"of 80730; AP7",A,"of 888030",flush=True)
        assert M==A==0

if __name__=="__main__":
    F=Search()
    print("SAT size",F.nv,len(F.cnf),flush=True)
    with Solver(name="g4",bootstrap_with=F.cnf) as s:
        for q in range(12,-1,-1):
            s.set_phases(F.phase)
            s.conf_budget(1800)
            start=monotonic()
            ans=s.solve_limited(assumptions=F.branch(q))
            print("q",q,{True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
                  "cumulative conflicts",s.accum_stats()["conflicts"],
                  "sec",round(monotonic()-start,2),flush=True)
            if ans:
                F.check(s.get_model())
                break
'''
Path("mc5ap7_anchor_sat_v1.py").write_text(src)
exec(compile(src,"mc5ap7_anchor_sat_v1.py","exec"))
```
