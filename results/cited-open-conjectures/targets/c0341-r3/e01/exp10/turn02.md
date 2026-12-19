```python
from itertools import product, combinations
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Exhaust all 3^7 period-one templates, including parity-preserving
# lengthenings. Coordinates are h0,h1,h2,h3,v0,v1,v2; diagonals have length 3.
profiles = sorted(product((1,2,3), repeat=7), key=lambda h:(h.count(3),h))
X = np.array([h+(3,) for h in profiles],dtype=np.int16)
start = time.monotonic()
end = start+255

def edges(n):
    for i in range(n):
        k=(i+1)%n
        for j in range(4):
            yield 4*i+j,4*k+j,j
        for j in range(3):
            yield 4*i+j,4*i+j+1,4+j
            yield 4*i+j,4*k+j+1,7

def shortcycles(n):
    # Every cycle contains a core vertex; translate that vertex to column 0.
    adj=[[] for _ in range(4*n)]
    for a,b,h in edges(n):
        adj[a].append((b,h)); adj[b].append((a,h))
    C=set()
    for root in range(4):
        def dfs(v,seen,cnt,dist):
            for u,h in adj[v]:
                d=dist+(3 if h==7 else 1)
                if d>7: continue
                cnt[h]+=1
                if u==root and len(seen)>=3: C.add(tuple(cnt))
                elif u not in seen and d<7: dfs(u,seen|{u},cnt,d)
                cnt[h]-=1
        dfs(root,{root},[0]*8,0)
    L=X@np.array(sorted(C),dtype=np.int16).T
    return np.where((L%2==1)&(L<=7),L,9).min(axis=1)

class Hom:
    def __init__(self,n,target):
        self.target=target
        if target=='P':
            sets=list(combinations(range(5),2))
            arc=[[not set(a).intersection(b) for b in sets] for a in sets]
        else:
            g=int(target)
            arc=[[(a-b)%g in (1,g-1) for b in range(g)] for a in range(g)]
        m=self.m=len(arc)
        self.n=n
        self.E=list(edges(n))
        self.S=S=Solver(name='g4')
        def var(v,a): return 1+m*v+a
        self.var=var
        self.gate=lambda j,L: 1+4*n*m+3*j+L-1
        reach=[np.eye(m,dtype=bool)]
        for t in range(3): reach.append(reach[-1]@np.array(arc,dtype=bool))
        self.reach=reach
        for v in range(4*n):
            S.add_clause([var(v,a) for a in range(m)])
            for a,b in combinations(range(m),2):
                S.add_clause([-var(v,a),-var(v,b)])
        S.add_clause([var(0,0)])
        for u,v,h in self.E:
            for L in ((3,) if h==7 else (1,2,3)):
                guard=[] if h==7 else [-self.gate(h,L)]
                for a in range(m):
                    ok=np.flatnonzero(reach[L][a])
                    for s,t in ((u,v),(v,u)):
                        S.add_clause(guard+[-var(s,a)]+[var(t,int(b)) for b in ok])
    def test(self,h,budget):
        self.S.conf_budget(budget)
        ans=self.S.solve_limited(assumptions=[self.gate(j,L) for j,L in enumerate(h)])
        if ans is not True: return ans,None
        model=set(self.S.get_model())
        c=tuple(next(a for a in range(self.m) if self.var(v,a) in model) for v in range(4*self.n))
        assert all(self.reach[3 if j==7 else h[j]][c[u],c[v]] for u,v,j in self.E)
        return True,c

def immediate_shortenings(h):
    for i,v in enumerate(h):
        if v==3: yield h[:i]+(1,)+h[i+1:]

old={}
total=Counter()
hard=[]
examples={}
for n in (3,4,5,6,7,8,9,10,11,12):
    if time.monotonic()>end: break
    gs=shortcycles(n)
    oracles={t:Hom(n,t) for t in ('7','5','P')}
    done={}
    stats=Counter()
    for z,h in enumerate(profiles):
        if z%16==0 and time.monotonic()>end: break
        gir=int(gs[z])
        if gir<7:
            stats['odd girth '+str(gir)]+=1
            continue
        inherited={done.get(a) for a in immediate_shortenings(h)}
        inherited.update(d.get(h) for k,d in old.items() if n%k==0)
        # 7 denotes a homomorphism to C7. 5 and P certify (5:2).
        if '7' in inherited:
            done[h]='7'; stats[(gir,'7')]+=1
            continue
        reason=[]
        for t in ('7','5','P'):
            if t in inherited:
                done[h]=t
                break
            ok,col=oracles[t].test(h,1200 if t=='7' else 3500)
            if ok is True:
                done[h]=t
                if t!='7' and t not in examples:
                    examples[t]=(n,h,gir,reason[:],col)
                break
            reason.append((t,'UNSAT' if ok is False else 'budget'))
        else:
            hard.append((n,h,gir,reason))
        stats[(gir,done.get(h,'unresolved'))]+=1
    old[n]=done
    total.update(stats)
    for o in oracles.values(): o.S.delete()
    print('n',n,'examined',sum(stats.values()),'histogram',dict(stats),
          'seconds',round(time.monotonic()-start,1),flush=True)
print('totals',dict(total))
print('first examples not certified via C7',examples)
print('unresolved',len(hard),hard[:20])
```
