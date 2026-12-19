```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from math import isqrt, comb
from time import monotonic
from pysat.solvers import Solver

def mask(s): return sum(1 << (int(i)-1) for i in s)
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
clauses=[[1]]+[[-ids[s,j+1],ids[s,j]] for s in var for j in (1,2)]
inc={s:[h for h in H if sub(s,h)] for s in L}
inside={h:[s for s in L if sub(s,h)] for h in H}
near={t:inc[t] for t in (A,B)}
rem={t:[s for s in ll if not set(inc[s])&set(near[t])] for t in (A,B)}

class Enc:
    def __init__(self,top=None):
        self.top=max(ids.values()) if top is None else top
        self.cl=clauses[:] if top is None else []
    def add(self,c,b):
        a=[]
        for x,k in c.items():
            if k<0:a.append((-k,-x));b-=k
            elif k:a.append((k,x))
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
            if q==-1:self.cl.append([-r,-x])
            elif q!=1:self.cl.append([-r,-x,q])
            return r
        self.cl.append([go(0,b)])
        go.cache_clear()

def ass(s,z):
    return ([ids[s,z]] if z else [])+([-ids[s,z+1]] if z<3 else [])
def val(m,s):return sum(ids[s,j] in m for j in (1,2,3))
def has(h):return [x for s,b in zip(ll,h) for x in (ass(s,b) if b else [-ids[s,2]])]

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

def base(u,v):
    enc=Enc();bd={}
    for r,b,j,k in pack:
        if (u is None and j) or (v is None and k):continue
        z=b+(u or 0)*j+(v or 0)*k
        if not r:assert z>=0
        else:bd[r]=min(bd.get(r,z),z)
    for r,z in bd.items():enc.add({ids[s,j]:k for s,k in r for j in (1,2,3)},z)
    if u is not None and v is not None:
        for t,w in [(A,v),(B,u)]:
            enc.add({ids[s,j]:2*j-1 for s in near[t]+rem[t] for j in (1,2,3)},9+6*w)
        # Necessary D^2 x_H >= 0. The marked-square constants cancel
        # because no plane contains both marks.
        for h in H:
            shift=u*sub(A,h)+v*sub(B,h)
            c={ids[h,j]:-(2*shift+2*j-1) for j in (1,2,3)}
            c.update({ids[s,j]:2*j-1 for s in inside[h] if s in ll for j in (1,2,3)})
            enc.add(c,0)
    return enc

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

def euler(h,u,v):
    c=Counter(); k0=u+v+2*u*v
    for s,b in zip(ll,h):
        k=len(inc[s])-1;w=comb(b,2)
        k0+=(-2-k*b)*w+k*int(b==3)-w*(u*(s in rem[A])+v*(s in rem[B]))
        for Hs in inc[s]:
            for j in (1,2,3):c[ids[Hs,j]]+=w
    for Hs in H:
        c[ids[Hs,3]]-=1
        for j in (2,3):c[ids[Hs,j]]-=(j-1)*(u*(Hs in near[A])+v*(Hs in near[B]))
    return c,k0

def numeric(z,u,v):
    a=3+u+v
    b={s:z.get(s,0) for s in L};b[A]=u;b[B]=v
    c={h:z[h]+u*sub(A,h)+v*sub(B,h) for h in H}
    V=a**3-sum(x**3 for x in c.values())
    P=comb(a-1,3)-sum(comb(x,3) for x in c.values())
    for s,x in b.items():
        k=len(inc[s])-1;d=a+k*x-sum(c[h] for h in inc[s])
        V+=k*x**3-3*d*x*x
        P+=(1-d)*comb(x,2)+k*comb(x,3)
    return V,P

def volume_budget(bl,u,v):
    a=3+u+v
    b=dict(zip(ll,bl));b[A]=u;b[B]=v
    vmax=a**3-sum(2*(len(inc[s])-1)*x**3+3*a*x*x for s,x in b.items())
    cost={};lower=[]
    for h in H:
        shift=u*sub(A,h)+v*sub(B,h)
        w=sum(b[s]**2 for s in inside[h])
        low=max(shift,isqrt(w)+int(isqrt(w)**2!=w),
                max(sum(b[s] for s in inside[h] if sub(p,s)) for p in pt if sub(p,h)))
        assert low<=shift+3
        vmax+=3*w*low-low**3
        if low>shift:lower.append(ids[h,low-shift])
        for x in range(low+1,shift+4):
            k=3*x*(x-1)+1-3*w
            assert k>0
            cost[ids[h,x-shift]]=k
    return vmax,cost,lower

for u,v in [(2,3),(3,3),(3,4),(3,5),(3,6),(2,2),(2,4),(2,5),
            (2,6),(2,7),(4,4),(4,5),(5,5)]:
    st=monotonic();be=base(u,v);counts=Counter();ex=[];maxub=None
    for h in sorted(profiles):
        en=Enc(be.top);c,k=euler(h,u,v);en.add(c,-1-k)
        hcla=be.cl+en.cl+[[x] for x in has(h)]
        with Solver(name='g4',bootstrap_with=hcla) as so:
            first=True
            while so.solve():
                if first:counts['heavy']+=1;first=False
                m=set(so.get_model());bl=tuple(val(m,s) for s in ll)
                al=[x for s,t in zip(ll,bl) for x in ass(s,t)]
                z={s:val(m,s) for s in var}
                V,P=numeric(z,u,v)
                assert P==k+sum(w for i,w in c.items() if i in m) and P<0
                ub,cost,lower=volume_budget(bl,u,v)
                assert V==ub-sum(w for i,w in cost.items() if i in m) and all(x in m for x in lower)
                counts['line']+=1;maxub=ub if maxub is None else max(maxub,ub)
                if ub>0:
                    counts['ubpos']+=1
                    ve=Enc(en.top);ve.add(cost,ub-1)
                    with Solver(name='g4',bootstrap_with=hcla+ve.cl) as vs:
                        if vs.solve(assumptions=al+lower):
                            mm=set(vs.get_model());zz={s:val(mm,s) for s in var}
                            vv,pp=numeric(zz,u,v);assert vv>=1 and pp<=-1
                            counts['candidate_line']+=1
                            if len(ex)<2:ex.append((vv,pp,[(name(s),zz[s]) for s in var if zz[s]]))
                so.add_clause([-x for x in al])
    print((u,v),'heavy orbits / labeled line extensions of representatives / positive cubic upper bound / actual joint V,P:',
          tuple(counts[t] for t in ('heavy','line','ubpos','candidate_line')),
          'max cubic upper bound:',maxub,'seconds:',round(monotonic()-st,2),flush=True)
    for e in ex:print('joint candidate before full interval checks:',e,flush=True)
```
