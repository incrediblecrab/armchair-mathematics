```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic
from pysat.solvers import Solver

def mask(s): return sum(1 << (int(x)-1) for x in s)
def sub(s,t): return s&t == s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1)
A,B=map(mask,('15','37'))
E=255
pt=[1<<i for i in range(8)]
L=[s for s in range(256) if s.bit_count()==2]
pair=list(map(mask,('15','26','37','48')))
Q=[i|j for i,j in combinations(pair,2) if i|j!=A|B]
H=sorted(Q+[s for s in range(256) if s.bit_count()==3 and not any(sub(s,t) for t in Q)])
F=[0]+pt+L+H+[E]
ll=[s for s in L if s not in (A,B)]
var=ll+H
ids={(s,j):2+3*i+j-1 for i,s in enumerate(var) for j in (1,2,3)}
inc={s:[h for h in H if sub(s,h)] for s in L}
inside={h:[s for s in L if sub(s,h)] for h in H}
pack=set()
for U,G in product(F,repeat=2):
    if U==G or not sub(U,G):continue
    blocks=[s^U for s in F if U!=s!=G and sub(U,s) and sub(s,G)]
    def walk(rest,path):
        if not rest:
            d=Counter(path);d[G]-=1;d[U]-=len(path)-1
            da,db=(sum(k for s,k in d.items() if sub(t,s)) for t in (A,B))
            pack.add((tuple((s,d[s]) for s in var if d[s]),-3*d[E],-da,-db))
            return
        p=rest&-rest
        for z in blocks:
            if z&p and sub(z,rest):walk(rest^z,path+[z|U])
    walk(U^G,[])

class Enc:
    def __init__(self,top=None):
        self.top=max(ids.values()) if top is None else top
        self.cl=([[1]]+[[-ids[s,j+1],ids[s,j]] for s in var for j in (1,2)]
                 if top is None else [])
    def le(self,c,b):
        a=[]
        for i,k in c.items():
            if k<0:a.append((-k,-i));b-=k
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
            if q==-1:self.cl.append([-r,-x])
            elif q!=1:self.cl.append([-r,-x,q])
            return r
        rt=go(0,b);go.cache_clear()
        return rt
def base(u,v):
    en=Enc(); bd={}
    for r,b,j,k in pack:
        if (u is None and j) or (v is None and k):continue
        z=b+(u or 0)*j+(v or 0)*k
        if not r:assert z>=0
        else:bd[r]=min(bd.get(r,z),z)
    for r,z in bd.items(): en.cl.append([en.le({ids[s,j]:k for s,k in r for j in (1,2,3)},z)])
    return en
def val(m,s):return sum(ids[s,j] in m for j in (1,2,3))
def ass(s,z):return ([ids[s,z]] if z else [])+([-ids[s,z+1]] if z<3 else [])
def has(h):return [x for s,b in zip(ll,h) for x in (ass(s,b) if b else [-ids[s,2]])]
group=[]
for ot in range(2):
    order=[0,3,2,1] if ot else [0,1,2,3]
    for flip in product(range(2),repeat=4):
        ip=[1<<(order[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        group.append([ll.index(sum(ip[i] for i in range(8) if s>>i&1)) for s in ll])
profiles=[]
with Solver(name='g4',bootstrap_with=base(None,None).cl) as so:
    while so.solve():
        m=set(so.get_model());h=tuple(val(m,s) if ids[s,2] in m else 0 for s in ll)
        orb={tuple(h[i] for i in p) for p in group};profiles.append(min(orb))
        for t in orb:so.add_clause([-x for x in has(t)])
assert len(profiles)==69

# Independent finite-pair audit: use ONLY complete disjoint partitions,
# not positivity of D^2 x_H, principal-truncation bounds, or Euler-slope cuts.
# Evaluate P and V from the unexpanded rank-four formulas at the actual
# marks. With lines fixed both separate over planes, so Boolean threshold
# differencing gives their exact linear forms, regardless of monotonicity.
def form(bl,u,v,cubic):
    b=dict(zip(ll,bl));b[A]=u;b[B]=v;a=3+u+v
    k0=(a**3 if cubic else comb(a-1,3));co={}
    for l,x in b.items():
        k=len(inc[l])-1
        k0+=(-2*k*x**3-3*a*x*x if cubic else
             (1-a-k*x)*comb(x,2)+k*comb(x,3))
    for h in H:
        sh=u*sub(A,h)+v*sub(B,h)
        w=sum((b[l]**2 if cubic else comb(b[l],2)) for l in inside[h])
        def term(x):return 3*w*x-x**3 if cubic else w*x-comb(x,3)
        low=0
        if cubic:
            low=max([0]+[sum(b[l] for l in inside[h] if sub(p,l))-sh for p in pt if sub(p,h)])
            assert low<=3
        k0+=term(sh+low)
        for j in range(low+1,4):co[ids[h,j]]=term(sh+j)-term(sh+j-1)
    return k0,co

def evalform(k,c,m):return k+sum(v for i,v in c.items() if i in m)
def direct(m,u,v):
    b={s:val(m,s) for s in ll};b[A]=u;b[B]=v;a=3+u+v
    c={h:val(m,h)+u*sub(A,h)+v*sub(B,h) for h in H}
    V=a**3-sum(x**3 for x in c.values())
    P=comb(a-1,3)-sum(comb(x,3) for x in c.values())
    for l,x in b.items():
        k=len(inc[l])-1;d=a+k*x-sum(c[h] for h in inc[l])
        V+=k*x**3-3*d*x*x;P+=(1-d)*comb(x,2)+k*comb(x,3)
    return V,P

for u,v in [(u,v) for u in range(2,6) for v in range(u,max(u,9-u)+1)]:
    st=monotonic();be=base(u,v);nheavy=nline=0;best=None;bv=None
    for h in profiles:
        en=Enc(be.top);kp,cp=form(h,u,v,False)
        en.cl.append([en.le(cp,-1-kp)])
        cls=be.cl+en.cl+[[i] for i in has(h)]
        with Solver(name='g4',bootstrap_with=cls) as so:
            first=True
            while so.solve():
                if first:nheavy+=1;first=False
                m=set(so.get_model());bl=tuple(val(m,s) for s in ll)
                al=[i for s,b in zip(ll,bl) for i in ass(s,b)]
                kv,cv=form(bl,u,v,True)
                V,P=direct(m,u,v)
                assert P==evalform(kp,cp,m)<0 and V==evalform(kv,cv,m)
                if best is None or V>best:best,bv=V,P
                nline+=1
                loc=Enc(en.top)
                with Solver(name='g4',bootstrap_with=cls+[[i] for i in al]) as chk:
                    while True:
                        old=len(loc.cl)
                        rt=loc.le({i:-x for i,x in cv.items()},kv-best-1)
                        chk.append_formula(loc.cl[old:])
                        if not chk.solve(assumptions=[rt]):break
                        mm=set(chk.get_model());vv,pp=direct(mm,u,v)
                        assert best<vv==evalform(kv,cv,mm) and pp<0
                        best,bv=vv,pp
                so.add_clause([-i for i in al])
    print((u,v),'partition-only negative Euler: heavy orbits, line lifts, exact maximum V, P at one maximum:',
          nheavy,nline,best,bv,'seconds:',round(monotonic()-st,2),flush=True)
```
