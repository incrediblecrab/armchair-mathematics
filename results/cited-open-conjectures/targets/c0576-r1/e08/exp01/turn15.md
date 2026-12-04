```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, ceil
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from pysat.solvers import Solver

def mask(s): return sum(1<<(int(i)-1) for i in s)
def sub(s,t): return s&t==s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1)
A,B=map(mask,('15','37')); E=255
pt=[1<<i for i in range(8)]
L=[s for s in range(256) if s.bit_count()==2]
pair=list(map(mask,('15','26','37','48')))
quad=[s|t for s,t in combinations(pair,2) if s|t!=A|B]
H=sorted(quad+[s for s in range(256) if s.bit_count()==3 and not any(sub(s,t) for t in quad)])
F=[0]+pt+L+H+[E]; ll=[s for s in L if s not in (A,B)]; var=ll+H
ids={(s,j):2+3*i+j-1 for i,s in enumerate(var) for j in (1,2,3)}
inc={s:[h for h in H if sub(s,h)] for s in L}
inside={h:[s for s in L if sub(s,h)] for h in H}
ints=[(U,G,[s for s in F if U!=s!=G and sub(U,s) and sub(s,G)])
      for U,G in product(F,repeat=2) if U!=G and sub(U,G)]
pack=set()
for U,G,mid in ints:
    def walk(rest,path):
        if not rest:
            d=Counter(path);d[G]-=1;d[U]-=len(path)-1
            da,db=(sum(k for s,k in d.items() if sub(t,s)) for t in (A,B))
            pack.add((tuple((s,d[s]) for s in var if d[s]),-3*d[E],-da,-db))
            return
        p=rest&-rest
        for s in mid:
            z=s^U
            if z&p and sub(z,rest):walk(rest^z,path+[s])
    walk(G^U,[])

class Enc:
    def __init__(self,top=None):
        self.top=max(ids.values()) if top is None else top
        self.cl=([[1]]+[[-ids[s,j+1],ids[s,j]] for s in var for j in (1,2)] if top is None else [])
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
            k,x=a[i];p,q=go(i+1,b),go(i+1,b-k)
            if p==q:return p
            if p==1 and q==-1:return -x
            self.top+=1;r=self.top
            if p!=1:self.cl.append([-r,p])
            if q!=1:self.cl.append([-r,-x,q])
            return r
        self.cl.append([go(0,b)]);go.cache_clear()
def base(u,v):
    en=Enc();bd={}
    for r,b,j,k in pack:
        if u is None and (j or k):continue
        z=b+(u or 0)*j+(v or 0)*k
        if not r:assert z>=0
        else:bd[r]=min(bd.get(r,z),z)
    for r,z in bd.items():en.add({ids[s,j]:k for s,k in r for j in (1,2,3)},z)
    return en
def val(m,s):return sum(ids[s,j] in m for j in (1,2,3))
def ass(s,z):return ([ids[s,z]] if z else [])+([-ids[s,z+1]] if z<3 else [])
def has(h):return [i for s,b in zip(ll,h) for i in (ass(s,b) if b else [-ids[s,2]])]
group=[]
for ot in range(2):
    order=[0,3,2,1] if ot else [0,1,2,3]
    for flip in product(range(2),repeat=4):
        ip=[1<<(order[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        group.append(tuple(var.index(sum(ip[i] for i in range(8) if s>>i&1)) for s in var))
profiles=[]
with Solver(name='g4',bootstrap_with=base(None,None).cl) as so:
    while so.solve():
        m=set(so.get_model());h=tuple(val(m,s) if ids[s,2] in m else 0 for s in ll)
        orbit={tuple(h[i] for i in p[:26]) for p in group}
        profiles.append(min(orbit))
        for t in orbit:so.add_clause([-i for i in has(t)])
assert len(profiles)==69

def form(bl,u,v,cubic):
    b=dict(zip(ll,bl));b[A]=u;b[B]=v;a=3+u+v
    k0=a**3 if cubic else comb(a-1,3);co={}
    for l,x in b.items():
        k=len(inc[l])-1
        k0+=(-2*k*x**3-3*a*x*x if cubic else (1-a-k*x)*comb(x,2)+k*comb(x,3))
    for h in H:
        sh=u*sub(A,h)+v*sub(B,h)
        w=sum((b[l]**2 if cubic else comb(b[l],2)) for l in inside[h])
        def term(x):return 3*w*x-x**3 if cubic else w*x-comb(x,3)
        low=max([0]+[sum(b[l] for l in inside[h] if sub(p,l))-sh for p in pt if sub(p,h)]) if cubic else 0
        assert low<=3
        k0+=term(sh+low)
        for j in range(low+1,4):co[ids[h,j]]=term(sh+j)-term(sh+j-1)
    return k0,co

# Keep V=0 as well as V>0 to obtain actual profiles to project, even
# though no profile passed the strict integer test in the finite scan.
keepers=set()
for u,v in [(2,3),(3,3),(3,4),(3,5),(3,6)]:
    be=base(u,v); here=set()
    for h in profiles:
        en=Enc(be.top);kp,cp=form(h,u,v,False);en.add(cp,-1-kp)
        cl=be.cl+en.cl+[[i] for i in has(h)]
        with Solver(name='g4',bootstrap_with=cl) as so:
            while so.solve():
                m=set(so.get_model());bl=tuple(val(m,s) for s in ll)
                al=[i for s,b in zip(ll,bl) for i in ass(s,b)]
                kv,cv=form(bl,u,v,True);ve=Enc(en.top)
                ve.add({i:-x for i,x in cv.items()},kv)
                with Solver(name='g4',bootstrap_with=cl+ve.cl+[[i] for i in al]) as vs:
                    while vs.solve():
                        m=set(vs.get_model());z=tuple(val(m,s) for s in var)
                        assert kv+sum(x for i,x in cv.items() if i in m)==0
                        orbit={tuple(z[i] for i in p) for p in group}
                        here.add(min(orbit))
                        for t in orbit:
                            if t[:26]==bl:
                                vs.add_clause([-i for s,b in zip(H,t[26:]) for i in ass(s,b)])
                so.add_clause([-i for i in al])
    keepers.update((u,z) for z in here)
    print('fixed marks',u,v,'distinct full residual orbits with P<=-1 and V>=0:',len(here),flush=True)

# For each orbit, exactly project the full nef system onto the unfixed
# real mark. The direction Y_B has interval witnesses, so the projection
# is either empty or [v_min,infinity). Phase I certifies empty systems.
def nef_endpoint(u,z):
    h=dict(zip(var,z))
    def h0(s):return h.get(s,0)+3*(s==E)+u*sub(A,s)
    rows=[{0:-1}];rhs=[-u];n=1
    for U,G,mid in ints:
        if not mid:continue
        atoms=[s for s in mid if not any(t!=s and sub(t,s) for t in mid)]
        inds=range(n,n+len(atoms)-1);n+=len(atoms)-1
        for s in mid:
            d=Counter({0:int(sub(B,s))-int(sub(B,U))});c=h0(s)-h0(U)
            if sub(atoms[-1],s):
                c-=h0(G)-h0(U);d[0]-=int(sub(B,G))-int(sub(B,U))
                for i,t in zip(inds,atoms):
                    if not sub(t,s):d[i]+=1
            else:
                for i,t in zip(inds,atoms):
                    if sub(t,s):d[i]-=1
            rows.append({j:k for j,k in d.items() if k});rhs.append(-c)
    def certified(r,b,n,j):
        rr=[];cc=[];dd=[]
        for i,row in enumerate(r):
            for col,k in row.items():rr.append(i);cc.append(col);dd.append(k)
        M=csr_matrix((dd,(rr,cc)),shape=(len(r),n))
        obj=np.zeros(n,dtype=int);obj[j]=1
        lp=linprog(obj,A_ub=M,b_ub=np.array(b),bounds=(None,None),method='highs')
        assert lp.success,lp.message
        w=[Q(float(x)).limit_denominator(100000) for x in lp.x]
        assert all(sum(k*w[col] for col,k in row.items())<=t for row,t in zip(r,b))
        lhs=Counter();dualval=0
        for i,raw in enumerate(lp.ineqlin.marginals):
            q=Q(float(-raw)).limit_denominator(100000)
            assert q>=0
            if q:
                for col,k in r[i].items():lhs[col]+=q*k
                dualval-=q*b[i]
        assert all(lhs[col]==-(col==j) for col in range(n)) and dualval==w[j]
        return w[j]
    phase=[dict(row) for row in rows]
    for row in phase:row[n]=-1
    if certified(phase+[{n:-1}],rhs+[0],n+1,n)>0:return None
    return certified(rows,rhs,n,0)

def vp(u,v,z):
    h=dict(zip(var,z));a=3+u+v
    b={s:h.get(s,0) for s in L};b[A]=u;b[B]=v
    c={s:h[s]+u*sub(A,s)+v*sub(B,s) for s in H}
    V=a**3-sum(x**3 for x in c.values())
    P=comb(a-1,3)-sum(comb(x,3) for x in c.values())
    for s,x in b.items():
        k=len(inc[s])-1;d=a+k*x-sum(c[t] for t in inc[s])
        V+=k*x**3-3*d*x*x;P+=(1-d)*comb(x,2)+k*comb(x,3)
    return V,P

out=Counter(); rays=Counter()
for u,z in sorted(keepers):
    lo=nef_endpoint(u,z)
    if lo is None:
        out['never nef']+=1;continue
    V,P=vp(u,0,z);v1,p1=vp(u,1,z);dv,dp=v1-V,p1-P
    assert vp(u,2,z)==(V+2*dv,P+2*dp)
    rays[(u,str(lo),V,dv,P,dp)]+=1
    hi=None;empty=False
    for k,b in [(-dv,V-1),(dp,-1-P)]:
        if k<0:lo=max(lo,Q(b,k))
        elif k>0:hi=Q(b,k) if hi is None else min(hi,Q(b,k))
        elif b<0:empty=True
    if empty or (hi is not None and lo>hi):out['empty even over reals']+=1
    elif hi is not None and ceil(lo)>hi:out['nonempty without integer']+=1
    else:
        out['integer hit']+=1
        print('HIT',u,ceil(lo),vp(u,ceil(lo),z),[(name(s),v) for s,v in zip(var,z) if v],flush=True)
print('distinct projected (fixed u, full residual) orbits:',len(keepers),'; exact projection outcomes:',dict(out))
print('nef ray descriptions (u, minimum v, V intercept, V slope, P intercept, P slope): multiplicity')
for k,m in sorted(rays.items()):print(k,':',m)
```
