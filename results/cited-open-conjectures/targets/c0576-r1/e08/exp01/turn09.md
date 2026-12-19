```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from math import lcm
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

def mask(s): return sum(1<<(int(x)-1) for x in s)
def sub(s,t): return s&t==s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1)
A,B=map(mask,('15','37')); E=255
pt=[1<<i for i in range(8)]
L=[s for s in range(256) if s.bit_count()==2]
pair=list(map(mask,('15','26','37','48')))
quads=[s|t for s,t in combinations(pair,2) if s|t!=A|B]
H=sorted(quads+[s for s in range(256) if s.bit_count()==3 and not any(sub(s,t) for t in quads)])
F=[0]+pt+L+H+[E]; ll=[s for s in L if s not in (A,B)]; var=ll+H
ids={(s,j):2+3*i+j-1 for i,s in enumerate(var) for j in (1,2,3)}
clauses=[[1]]+[[-ids[s,j+1],ids[s,j]] for s in var for j in (1,2)]
inc={s:[h for h in H if sub(s,h)] for s in L}
near={t:inc[t] for t in (A,B)}
rem={t:[s for s in ll if not set(inc[s])&set(near[t])] for t in (A,B)}
ss=near[B]+rem[B]
atoms=[B]+[p for p in pt if not sub(p,B)]
S=ss+[A]
M=[[int(sub(p,s)) for p in atoms] for s in S]
mat=np.array(M)
class Enc:
    def __init__(self,top=None):
        self.top=max(ids.values()) if top is None else top
        self.cl=clauses[:] if top is None else []
    def add(self,c,b):
        a=[]
        for i,k in c.items():
            if k<0:a.append((-k,-i)); b-=k
            elif k:a.append((k,i))
        a.sort(reverse=True)
        suffix=[0]*(len(a)+1)
        for i in reversed(range(len(a))):suffix[i]=suffix[i+1]+a[i][0]
        @lru_cache(None)
        def go(i,b):
            if b<0:return -1
            if b>=suffix[i]:return 1
            k,x=a[i]
            p,q=go(i+1,b),go(i+1,b-k)
            if p==q:return p
            if p==1 and q==-1:return -x
            self.top+=1;r=self.top
            if p!=1:self.cl.append([-r,p])
            if q!=1:self.cl.append([-r,-x,q])
            return r
        self.cl.append([go(0,b)]);go.cache_clear()
def val(m,s):return sum(ids[s,j] in m for j in (1,2,3))
def ass(s,z):return ([ids[s,z]] if z else [])+([-ids[s,z+1]] if z<3 else [])
pack=set()
for U,G in product(F,repeat=2):
    if U==G or not sub(U,G):continue
    blocks=[s^U for s in F if U!=s!=G and sub(U,s) and sub(s,G)]
    def walk(rest,path):
        if not rest:
            d=Counter(path);d[G]-=1;d[U]-=len(path)-1
            da,db=(sum(k for s,k in d.items() if sub(t,s)) for t in (A,B))
            if db==0:pack.add((tuple((s,d[s]) for s in var if d[s]),-3*d[E],-da))
            return
        p=rest&-rest
        for z in blocks:
            if z&p and sub(z,rest):walk(rest^z,path+[z|U])
    walk(U^G,[])
def base(u):
    enc=Enc();bd={}
    for r,b,j in pack:
        if u is None and j:continue
        z=b+(u or 0)*j
        if not r:assert z>=0
        else:bd[r]=min(bd.get(r,z),z)
    for r,z in bd.items():enc.add({ids[s,j]:k for s,k in r for j in (1,2,3)},z)
    if u is not None:
        for p in atoms:
            enc.add({ids[s,j]:1 for s in ss if sub(p,s) for j in (1,2,3)},3+u-u*sub(p,A))
    return enc
group=[]
for ot in range(2):
    order=[0,3,2,1] if ot else [0,1,2,3]
    for flip in product(range(2),repeat=4):
        ip=[1<<(order[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        group.append({s:sum(ip[i] for i in range(8) if s>>i&1) for s in F})
def has(h):return [x for s,b in zip(ll,h) for x in (ass(s,b) if b else [-ids[s,2]])]
prof=[]
with Solver(name='g4',bootstrap_with=base(None).cl) as so:
    while so.solve():
        m=set(so.get_model()); h={s:val(m,s) if ids[s,2] in m else 0 for s in ll}
        orb={tuple(h[g[s]] for s in ll) for g in group};prof.append(min(orb))
        for t in orb:so.add_clause([-x for x in has(t)])
assert len(prof)==69

def euler(h,u,v):
    c=Counter(); k0=u+v+2*u*v
    for s,b in zip(ll,h):
        k=len(inc[s])-1;w=b*(b-1)//2
        k0+=(-2-k*b)*w+k*int(b==3)-w*(u*(s in rem[A])+v*(s in rem[B]))
        for Hs in inc[s]:
            for j in (1,2,3):c[ids[Hs,j]]+=w
    for Hs in H:
        c[ids[Hs,3]]-=1
        for j in (2,3):c[ids[Hs,j]]-=(j-1)*(u*(Hs in near[A])+v*(Hs in near[B]))
    return c,k0

# No Hodge-index/strict-square assumption, principal-truncation
# realizability, or rank-three vanishing theorem enters either test.
# An empty-flag witness on E yields weights on the seven atoms:
# merge 3 and 7, then subtract v from their combined weight.
# A pencil budget at p!=B is the [p,E] partition using cl(p+B)
# and all lines through p outside it; the budget at B uses [B,E].
for u in (2,3,4,5):
    mco={ids[s,j]:j-1 for s in ss for j in (2,3)}
    enc=base(u);enc.add({i:-k for i,k in mco.items()},-2-2*u)
    cuts=set();good=[];checked=0
    with Solver(name='g4',bootstrap_with=enc.cl) as so:
        while so.solve():
            m=set(so.get_model());z={s:val(m,s) for s in ss};d=[z[s] for s in ss]+[u]
            checked+=1
            lp=linprog(np.ones(len(atoms)),A_ub=-mat,b_ub=-np.array(d),bounds=(0,None),method='highs')
            assert lp.success
            if lp.fun>u+3+1e-7:
                y=tuple(Q(float(-x)).limit_denominator(10000) for x in lp.ineqlin.marginals)
                assert min(y)>=0 and all(sum(v*row[j] for v,row in zip(y,M))<=1 for j in range(len(atoms)))
                assert sum(v*w for v,w in zip(y,d))>u+3
                den=lcm(*(x.denominator for x in y))
                yy=[int(x*den) for x in y]
                assert y not in cuts
                cuts.add(y);old=len(enc.cl)
                enc.add({ids[s,j]:v for s,v in zip(ss,yy) for j in (1,2,3)},(u+3)*den-yy[-1]*u)
                so.append_formula(enc.cl[old:])
            else:
                w=[Q(float(x)).limit_denominator(10000) for x in lp.x]
                assert min(w)>=0 and sum(w)<=u+3 and all(sum(k*v for k,v in zip(row,w))>=c for row,c in zip(M,d))
                orb={tuple(z[g[s]] for s in ss) for g in group}
                good.append((len(orb),[(name(s),v) for s,v in z.items() if v],
                             (u+3)**2-sum(x*x for x in d),1+2*u-sum(x*(x-1)//2 for x in d[:-1])))
                for zz in orb:so.add_clause([-i for s,v in zip(ss,zz) for i in ass(s,v)])
    print('negative-slope restriction',u,'exact separated cuts',len(cuts),'feasible orbits:',good,flush=True)

    # The other half-line needs no square bound at all if this relaxation
    # already rejects its finite endpoint. Do not silently drop a survivor.
    v0=max(6 if u==5 else u,10-u)
    e=base(u);e.add(mco,1+2*u)
    for y in cuts:
        den=lcm(*(x.denominator for x in y)); yy=[int(x*den) for x in y]
        e.add({ids[s,j]:v for s,v in zip(ss,yy) for j in (1,2,3)},(u+3)*den-yy[-1]*u)
    left=[]
    for h in prof:
        ee=Enc(e.top);c,k=euler(h,u,v0);ee.add(c,-1-k)
        with Solver(name='g4',bootstrap_with=e.cl+ee.cl) as so:
            if so.solve(assumptions=has(h)):
                m=set(so.get_model());left.append(([(name(s),b) for s,b in zip(ll,h) if b],
                    [(name(s),val(m,s)) for s in ss if val(m,s)]))
    print('nonnegative slope, v >=',v0,'u',u,'remaining heavy-line orbits:',len(left),'examples:',left[:3],flush=True)
```
