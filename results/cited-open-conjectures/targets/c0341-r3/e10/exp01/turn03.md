```python
from pathlib import Path
import sys
work = Path("/tmp/ico_palette_3u1rx0_w")
sys.path.insert(0,str(work))
src = r'''
from icopal import *
from functools import lru_cache
from threading import Timer
from pysat.solvers import Solver
from pysat.card import CardEnc
from itertools import combinations
import time

class Screen:
    def __init__(self, lo=5, hi=8, pairs=True):
        self.s = Solver(name="cadical195")
        self.top=1
        self.s.add_clause([1])
        def new():
            self.top+=1
            return self.top
        self.q=[[new() for j in range(3)] for e in E]
        for a,b,c in self.q:
            self.s.add_clause([-b,a]); self.s.add_clause([-c,b])
        units=[x[2] for x in self.q]
        for lits,k in [(units,hi),([-x for x in units],30-lo)]:
            cn=CardEnc.atmost(lits,k,top_id=self.top,encoding=1)
            self.top=cn.nv
            self.s.append_formula(cn.clauses)
        def clause(*args):
            if 1 not in args:
                self.s.add_clause([x for x in args if x!=-1])
        @lru_cache(None)
        def le(terms,r):
            # Literal for sum(z) <= r, z=p-1 on even paths, 4-p on odd paths.
            if r<0: return -1
            if r>=3*len(terms): return 1
            if len(terms)==1:
                t=terms[0]
                return -self.q[t-1][r] if t>0 else self.q[-t-1][2-r]
            n=len(terms)//2
            a,b=terms[:n],terms[n:]
            h=new()
            for k in range(max(0,r+1-3*len(b)),min(3*len(a),r+1)+1):
                clause(-h,le(a,k-1),le(b,r-k))
            for k in range(max(0,r-3*len(b)),min(3*len(a),r)+1):
                clause(h,-le(a,k),-le(b,r-k))
            return h
        row=[]; g9=[]; g11=[]; g15=[]; geom=[]
        for c0 in induced:
            c=tuple(sorted(c0)); n=len(c)
            for k in range(1,n+1,2):
                for f0 in combinations(c,k):
                    f=set(f0); base=2*n-k
                    ts=tuple(-(i+1) if i in f else i+1 for i in c)
                    def lim(L): return le(ts,(L-base)//2)
                    clause(-lim(7))
                    g9.append(lim(9)); g11.append(lim(11)); g15.append(lim(15))
                    row.append([1 if i+1 in ts else -1 if -(i+1) in ts else 0 for i in range(30)])
                    geom.append((c,k))
        row=np.array(row,dtype=np.int8)
        g9,g11,g15=map(np.array,(g9,g11,g15))
        def wide(head,*tails):
            a=set(head)
            for t in tails: a.update(t.tolist())
            a.discard(-1)
            if 1 not in a:
                self.s.add_clause(sorted(a))
        for i in range(30):
            wide([-self.q[i][0],self.q[i][2]],g9[row[:,i]!=0])
        if pairs:
            for i,j in combinations(range(30),2):
                for sign in (-1,1):
                    a=abs(row[:,i]+sign*row[:,j])
                    wide([-self.q[e][0] for e in (i,j)]+[self.q[e][2] for e in (i,j)],
                         g9[a==1],g11[a==2])
        # Every cut either misses a unit edge or has an ineligible k=2 residual.
        # Residual signed length is L-2q with q odd and <=6.
        neg=(row<0).sum(axis=1)
        for d in D[:2048]:
            q=neg+row@d
            assert np.all(q%2==1)
            wide([units[i] for i in np.flatnonzero(d==0)],g11[q==3],g15[q==5])
        self.rows=len(row)
    def fix(self,i,p):
        return ([self.q[i][p-2]] if p>1 else [])+([-self.q[i][p-1]] if p<4 else [])
    def run(self, fixed, seconds=4):
        # Conflict budget works also for CaDiCaL, which does not support asynchronous interrupts.
        ass=[a for i,p in fixed for a in self.fix(i,p)]
        self.s.conf_budget(int(3000*seconds))
        r=self.s.solve_limited(assumptions=ass)
        if r is not True: return r,None
        m=set(self.s.get_model())
        p=np.array([1+sum(x in m for x in q) for q in self.q])
        return True,p
    def block(self,p):
        self.s.add_clause([-x for i,a in enumerate(p) for x in self.fix(i,int(a))])

def five_templates():
    autos=[[ix[tuple(sorted((f[u],f[v])))] for u,v in E]
           for f in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    seen=set()
    for c in sorted((c for c in C if len(c)==5),key=lambda c:c not in induced):
        for other in [(2,4,4,4,4),(3,3,4,4,4)]:
            for pat in sorted(set(it.permutations(other))):
                w=tuple(sorted(zip(c,pat)))
                if w not in seen:
                    orb={tuple(sorted((f[i],p) for i,p in w)) for f in autos}
                    seen.update(orb)
                    yield w,len(orb)
'''
(work/"icoscreen.py").write_text(src)
from icoscreen import *
t=time.monotonic()
s=Screen()
print("induced signed inequalities, variables, clauses, setup seconds:",
      s.rows,s.s.nof_vars(),s.s.nof_clauses(),round(time.monotonic()-t,2),flush=True)
ws=list(five_templates())
print("fatal pentagon witness orbits and labeled count:",len(ws),sum(n for w,n in ws),flush=True)
for j,(w,n) in enumerate(ws):
    if time.monotonic()-t>215: break
    r,p=s.run(w,1)
    if r is not True:
        print(j,w,n,"UNSAT" if r is False else "budget",flush=True)
    else:
        assert eligible(p) and midpoint(p) is None and not cutres(p)
        print(j,w,n,"survivor","".join(map(str,p)),palette(p),tuple(map(str,price(p))),flush=True)
```
