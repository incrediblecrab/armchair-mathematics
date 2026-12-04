```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver

def mask(s): return sum(1 << (int(x)-1) for x in s)
def sub(s,t): return s&t == s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1)
A,B=map(mask,('15','37'))
E=255
pt=[1<<i for i in range(8)]
L=[s for s in range(256) if s.bit_count()==2]
pair=list(map(mask,('15','26','37','48')))
quad=[s|t for s,t in combinations(pair,2) if s|t!=A|B]
H=sorted(quad+[s for s in range(256) if s.bit_count()==3 and not any(sub(s,t) for t in quad)])
F=[0]+pt+L+H+[E]
ll=[s for s in L if s not in (A,B)]
var=ll+H
ids={(s,j):2+3*i+j-1 for i,s in enumerate(var) for j in (1,2,3)}
inc={s:[h for h in H if sub(s,h)] for s in L}
near={t:inc[t] for t in (A,B)}
rem={t:[s for s in ll if not set(inc[s])&set(near[t])] for t in (A,B)}

tight=set()
for U,G in product(F,repeat=2):
    if U==G or not sub(U,G): continue
    blocks=[s^U for s in F if U!=s!=G and sub(U,s) and sub(s,G)]
    def walk(rest,path):
        if not rest:
            d=Counter(path); d[G]-=1; d[U]-=len(path)-1
            if all(sum(k for s,k in d.items() if sub(t,s))==0 for t in (A,B)):
                tight.add((tuple((s,d[s]) for s in var if d[s]),-3*d[E]))
            return
        p=rest&-rest
        for z in blocks:
            if z&p and sub(z,rest): walk(rest^z,path+[z|U])
    walk(U^G,[])
tight.discard(((),0))
assert len(tight)==355

# Derive signed bounds directly, without imposing a height domain or using LP.
# If the row is k*x + rest <= b, substitute prior signed bounds for -rest.
ub={}
waves=[]
while True:
    prev=dict(ub)
    for r,b in sorted(tight):
        for s,k in r:
            if any((t,-1 if j>0 else 1) not in prev for t,j in r if t!=s):continue
            val=(b+sum(abs(j)*prev[t,-1 if j>0 else 1] for t,j in r if t!=s))//abs(k)
            key=(s,1 if k>0 else -1)
            if key not in ub or val<ub[key]:ub[key]=val
    if ub==prev:break
    waves.append((sum((s,-1) in ub and ub[s,-1]<=0 for s in var),
                  sum((s,1) in ub and ub[s,1]<=3 for s in var)))
print('simultaneous substitution waves: (#proved >=0, #proved <=3)',waves,flush=True)

class Enc:
    def __init__(self,top=None):
        self.top=max(ids.values()) if top is None else top
        self.cl=([[1]]+[[-ids[s,j+1],ids[s,j]] for s in var for j in (1,2)]
                 if top is None else [])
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
            k,x=a[i]; p,q=go(i+1,b),go(i+1,b-k)
            if p==q:return p
            if p==1 and q==-1:return -x
            self.top+=1;r=self.top
            if p!=1:self.cl.append([-r,p])
            if q!=1:self.cl.append([-r,-x,q])
            return r
        rt=go(0,b);go.cache_clear()
        return rt
base=Enc()
for r,b in sorted(tight):
    base.cl.append([base.le({ids[s,j]:k for s,k in r for j in (1,2,3)},b)])
def height(m,s):return sum(ids[s,j] in m for j in (1,2,3))
def hat(s,b):
    if b==0:return [-ids[s,2]]
    return [ids[s,b]]+([-ids[s,3]] if b==2 else [])
def lim(so,enc,c,b):
    aux=Enc(enc.top)
    root=aux.le(c,b)
    so.append_formula(aux.cl);enc.top=aux.top
    return root
for t in (A,B):
    co={ids[s,j]:-(j-1) for s in near[t]+rem[t] for j in (2,3)}
    with Solver(name='g4',bootstrap_with=base.cl) as so:
        loc=Enc(base.top)
        assert not so.solve(assumptions=[lim(so,loc,co,-13)])
        assert so.solve(assumptions=[lim(so,loc,co,-12)])
        m=set(so.get_model())
        print('exact max m_'+name(t),12,'attained on projection:',
              [(name(s),height(m,s)) for s in near[t]+rem[t] if height(m,s)>=2],flush=True)

# Minimize P(6,6) over the mark-independent packing relaxation alone.
# Fix only the heavy-line profile, which linearizes P in plane thresholds.
group=[]
for sw,ot in product(range(2),repeat=2):
    order=[2,1,0,3] if sw else [0,1,2,3]
    if ot:order[1],order[3]=order[3],order[1]
    for flip in product(range(2),repeat=4):
        ip=[1<<(order[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        group.append([ll.index(sum(ip[i] for i in range(8) if s>>i&1)) for s in ll])
def has(h):return [x for s,b in zip(ll,h) for x in hat(s,b)]
profiles=[]
with Solver(name='g4',bootstrap_with=base.cl) as so:
    while so.solve():
        m=set(so.get_model());h=tuple(height(m,s) if ids[s,2] in m else 0 for s in ll)
        orb={tuple(h[i] for i in g) for g in group};profiles.append(min(orb))
        for p in orb:so.add_clause([-x for x in has(p)])
assert len(profiles)==41
def euler(h):
    c=Counter(); k0=84
    for s,b in zip(ll,h):
        k=len(inc[s])-1; w=b*(b-1)//2
        k0+=(-2-k*b)*w+k*int(b==3)-6*w*((s in rem[A])+(s in rem[B]))
        for Hs in inc[s]:
            for j in (1,2,3):c[ids[Hs,j]]+=w
    for Hs in H:
        c[ids[Hs,3]]-=1
        for j in (2,3):c[ids[Hs,j]]-=6*(j-1)*((Hs in near[A])+(Hs in near[B]))
    return c,k0
best=None;ans=None;checks=0
for h in sorted(profiles):
    c,k=euler(h);loc=Enc(base.top)
    with Solver(name='g4',bootstrap_with=base.cl) as so:
        assumptions=has(h)
        while True:
            tests=assumptions if best is None else assumptions+[lim(so,loc,c,best-1-k)]
            checks+=1
            if not so.solve(assumptions=tests):break
            m=set(so.get_model());v=k+sum(w for i,w in c.items() if i in m)
            assert best is None or v<best
            best=v;ans=[(name(s),height(m,s)) for s in var if height(m,s)]
print('sharp lower bound on P(6,6) using only 355 tight rows:',best,
      '; heavy-line orbits:',len(profiles),'; SAT calls:',checks,flush=True)
print('one minimizer in the relaxation (not asserted nef):',ans,flush=True)
```
