```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver
from fractions import Fraction
from scipy.optimize import linprog
import numpy as np

def mask(s): return sum(1<<(int(x)-1) for x in s)
def sub(s,t): return s&t==s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1)
A,B=map(mask,('15','37'))
E=255
pt=[1<<i for i in range(8)]
L=[s for s in range(256) if s.bit_count()==2]
pair=list(map(mask,('15','26','37','48')))
Q=[i|j for i,j in combinations(pair,2) if i|j!=A|B]
H=sorted(Q+[s for s in range(256) if s.bit_count()==3 and not any(sub(s,t) for t in Q)])
F=[0]+pt+L+H+[E]
var=[s for s in L if s not in (A,B)]+H
ix={(s,j):2+3*i+j-1 for i,s in enumerate(var) for j in (1,2,3)}
clauses=[[1]]+[[-ix[s,j+1],ix[s,j]] for s in var for j in (1,2)]
inc={s:[h for h in H if sub(s,h)] for s in L}
near={t:inc[t] for t in (A,B)}
rem={t:[s for s in L if s not in (A,B) and not set(inc[s])&set(near[t])] for t in (A,B)}
ss=near[B]+rem[B]
atoms=[B]+[p for p in pt if not sub(p,B)]
class Enc:
    def __init__(self):
        self.top=max(ix.values());self.cl=clauses[:]
    def le(self,c,b):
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
            self.top+=1
            r=self.top
            if p!=1:self.cl.append([-r,p])
            if q!=1:self.cl.append([-r,-x,q])
            return r
        rt=go(0,b);go.cache_clear()
        return rt
    def add(self,c,b):self.cl.append([self.le(c,b)])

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

group=[]
for ot in range(2):
    order=[0,3,2,1] if ot else [0,1,2,3]
    for flip in product(range(2),repeat=4):
        ip=[1<<(order[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        group.append({s:sum(ip[i] for i in range(8) if s>>i&1) for s in F})
def ass(s,z):
    return ([ix[s,z]] if z else [])+([-ix[s,z+1]] if z<3 else [])
def val(m,s):return sum(ix[s,j] in m for j in (1,2,3))
def base(u):
    enc=Enc()
    br={}
    for r,b,k in pack:
        bd=b+k*u
        if r:br[r]=min(br.get(r,bd),bd)
        else:assert bd>=0
    for r,b in sorted(br.items()):
        enc.add({ix[s,j]:k for s,k in r for j in (1,2,3)},b)
    for p in atoms:
        enc.add({ix[s,j]:1 for s in ss if sub(p,s) for j in (1,2,3)},3+u-u*sub(p,A))
    return enc

# On the principal truncation along B, atoms are B and the six other points.
# The restricted height at E is u+3 after subtracting v at atom B.
# Rank-two heights are u at A, residual heights on ss, and no others.
# For square zero, each atom carrying positive weight is pencil-saturated:
# sum_p w_p * sum_{S contains p} b_S <= (u+3)^2,
# while each S has w(S)>=b_S, so equality holds throughout.
# In particular every positive line admits a saturated atom; its weight is exact.
for u in (2,3,4,5):
    enc=base(u)
    c={ix[s,j]:2*j-1 for s in ss for j in (1,2,3)}
    enc.add(c,9+6*u);enc.add({i:-k for i,k in c.items()},-9-6*u)
    saturated={p:enc.le({ix[s,j]:-1 for s in ss if sub(p,s) for j in (1,2,3)},
                          -(3+u-u*sub(p,A))) for p in atoms}
    for s in ss+[A]:
        enc.cl.append(([] if s==A else [-ix[s,1]])+[saturated[p] for p in atoms if sub(p,s)])
    profiles=[]; nes=0;bad=0;allnum=0
    with Solver(name='g4',bootstrap_with=enc.cl) as so:
        while so.solve():
            m=set(so.get_model()); z={s:val(m,s) for s in ss}
            orbit={tuple(z[g[s]] for s in ss) for g in group};allnum+=len(orbit);nes+=1
            for zz in orbit:so.add_clause([-i for s,v in zip(ss,zz) for i in ass(s,v)])
            z[A]=u
            sat=[p for p in atoms if sum(z[s] for s in z if sub(p,s))==u+3]
            pos=[s for s in z if z[s]]
            # Exact decision: every nonempty bounded polytope of witness weights
            # has a basic feasible point. Prefer a rationalized LP primal first.
            M=np.array([[int(sub(p,s)) for p in sat] for s in pos]+[[1]*len(sat)],dtype=int)
            b=np.array([z[s] for s in pos]+[u+3],dtype=int)
            lp=linprog(np.zeros(len(sat)),A_eq=M,b_eq=b,bounds=(0,None),method='highs')
            if lp.success:
                w=[Fraction(float(x)).limit_denominator(10000) for x in lp.x]
                assert min(w)>=0 and all(sum(k*t for k,t in zip(row,w))==v for row,v in zip(M.tolist(),b.tolist()))
                profiles.append(tuple(sorted((name(s),v) for s,v in z.items() if v)))
            else:
                import sympy as sp
                mm,bb=sp.Matrix(M),sp.Matrix(b)
                for k in range(1,mm.rank()+1):
                    for jj in combinations(range(len(sat)),k):
                        v=sp.linsolve((mm[:,list(jj)],bb))
                        assert not v or any(x<0 for x in next(iter(v))) or mm[:,list(jj)].rank()<k
                bad+=1
    print('u',u,'square-zero restriction profiles, before weight check:',nes,'orbits /',allnum,
          'labeled; rejected:',bad,'exact witnesses:',len(profiles),flush=True)
    for z in profiles[:12]: print(z,flush=True)

# For the nondegenerate u=5 strip, distinguish the exact range of larger
# marks using the Euler projection. Prior SAT run left only the no-heavy-line
# orbit at v=5; the slope is nonnegative by the rank-three theorem.
u=5
enc=base(u)
c={ix[s,j]:2*j-1 for s in ss for j in (1,2,3)};enc.add(c,8+6*u)
enc.add({ix[s,j]:j-1 for s in ss for j in (2,3)},1+2*u)
for s in var[:26]:enc.cl.append([-ix[s,2]])
for v in (5,6,7,8,12,24):
    c=Counter()
    for h in H:
        c[ix[h,3]]-=1
        for j in (2,3):c[ix[h,j]]-=(j-1)*(u*(h in near[A])+v*(h in near[B]))
    rt=enc.le(c,-1-(u+v+2*u*v))
    with Solver(name='g4',bootstrap_with=enc.cl) as so:
        ok=so.solve(assumptions=[rt])
        print('u=5 positive-square empty-heavy case: Euler negative possible for v>=',v,':',ok,flush=True)
        if ok:
            m=set(so.get_model())
            print('nonzero planes',[(name(h),val(m,h)) for h in H if val(m,h)],flush=True)
```
