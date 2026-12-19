```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver
import time

def mask(s): return sum(1 << (int(i)-1) for i in s)
def sub(s,t): return s&t == s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1)
E=255
A,B=map(mask,('15','37'))
L=[s for s in range(256) if s.bit_count()==2]
pair=list(map(mask,('15','26','37','48')))
Q=[i|j for i,j in combinations(pair,2) if i|j!=A|B]
H=sorted(Q+[s for s in range(256) if s.bit_count()==3 and not any(sub(s,t) for t in Q)])
F=[0]+[1<<i for i in range(8)]+L+H+[E]
lines=[s for s in L if s not in (A,B)]
var=lines+H
inc={s:[h for h in H if sub(s,h)] for s in lines}
near={t:[h for h in H if sub(t,h)] for t in (A,B)}
remote={t:[s for s in lines if not set(inc[s]).intersection(near[t])] for t in (A,B)}
ids={(s,j):2+3*i+j-1 for i,s in enumerate(var) for j in (1,2,3)}
clauses=[[1]]+[[-ids[s,j+1],ids[s,j]] for s in var for j in (1,2)]
top0=max(ids.values())
pack=set()
for U,G in product(F,repeat=2):
    if U==G or not sub(U,G): continue
    blocks=[s^U for s in F if U!=s!=G and sub(U,s) and sub(s,G)]
    def walk(rest,path):
        if not rest:
            d=Counter(path); d[G]-=1; d[U]-=len(path)-1
            da,db=(sum(k for s,k in d.items() if sub(t,s)) for t in (A,B))
            assert da<=0 and db<=0
            if db==0:
                r=tuple((s,d[s]) for s in var if d[s])
                if r: pack.add((r,-3*d[E],-da))
            return
        p=rest&-rest
        for z in blocks:
            if z&p and sub(z,rest): walk(rest^z,path+[z|U])
    walk(U^G,[])

class Enc:
    def __init__(self,top):
        self.top=top
        self.cl=[]
    def le(self,coef,b):
        # Positive-weight Boolean knapsack, using only exact integer arithmetic.
        a=[]
        for i,k in coef.items():
            if k<0: a.append((-k,-i)); b-=k
            if k>0: a.append((k,i))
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
            if q==-1:self.cl.append([-r,-x])
            elif q!=1:self.cl.append([-r,-x,q])
            return r
        root=go(0,b)
        go.cache_clear()
        return root

def makebase(u):
    enc=Enc(top0)
    tight={}
    for r,b,k in pack:
        if u is None and k:continue
        bd=b+k*(u or 0)
        tight[r]=min(tight.get(r,bd),bd)
    for r,b in sorted(tight.items()):
        c={ids[s,j]:k for s,k in r for j in (1,2,3)}
        enc.cl.append([enc.le(c,b)])
    if u is not None:
        # On the rank-3 principal truncation along B the move sizes are
        # u, the heights on near[B], and the heights on remote[B].
        # D big and nef forces deg(D^2 Y_B)>0, hence strict square budget.
        # Rank-three Theorem A then gives 1+2u-m_B >= 0.
        ss=near[B]+remote[B]
        for weights,b in [((1,3,5),8+6*u),((0,1,2),1+2*u)]:
            c={ids[s,j]:weights[j-1] for s in ss for j in (1,2,3)}
            enc.cl.append([enc.le(c,b)])
    return clauses+enc.cl,enc.top

group=[]
for ot in range(2):
    order=[0,3,2,1] if ot else [0,1,2,3]
    for flip in product(range(2),repeat=4):
        ip=[1<<(order[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        group.append([lines.index(sum(ip[i] for i in range(8) if s>>i&1)) for s in lines])
def heavyass(h):
    return [(-ids[s,2] if b==0 else ids[s,2]) for s,b in zip(lines,h)]+[
        ids[s,3] if b==3 else -ids[s,3] for s,b in zip(lines,h) if b]
base,top=makebase(None)
profiles=[]
with Solver(name='g4',bootstrap_with=base) as so:
    while so.solve():
        m=set(so.get_model())
        h=tuple(3 if ids[s,3] in m else 2 if ids[s,2] in m else 0 for s in lines)
        orbit={tuple(h[i] for i in p) for p in group}
        profiles.append(min(orbit))
        for t in orbit:so.add_clause([-x for x in heavyass(t)])
profiles.sort()
print('exactly packing-compatible heavy-line profiles, ordered marks:',len(profiles),
      sorted(Counter(sum(b>0 for b in h) for h in profiles).items()),flush=True)

def euler(h,u,v):
    # P(u,v)=const+sum c_i [h_i>=j], for a fixed heavy-line profile.
    c=Counter(); k0=u+v+2*u*v
    for s,b in zip(lines,h):
        k=len(inc[s])-1; w=b*(b-1)//2
        k0+=(-2-k*b)*w+k*int(b==3)
        k0-=w*(u*(s in remote[A])+v*(s in remote[B]))
        for Hs in inc[s]:
            for j in (1,2,3):c[ids[Hs,j]]+=w
    for Hs in H:
        c[ids[Hs,3]]-=1
        for j in (2,3):
            c[ids[Hs,j]]-=(j-1)*(u*(Hs in near[A])+v*(Hs in near[B]))
    return c,k0

# v is the larger mark. For u<=5 its Euler slope is nonnegative on hits,
# so P(u,v)<=-1 implies P(u,v0)<=-1 for v0<=v, even if D(u,v0) isn't nef.
# For u,v>=6 both slopes are positive by the certified bound m_A,m_B<=12.
for u in (6,2,3,4,5):
    start=time.monotonic()
    base,top=makebase(None if u==6 else u)
    tests=[u] if u==6 else sorted({u,max(u,10-u)})
    ok={v:[] for v in tests}
    for h in profiles:
        with Solver(name='g4',bootstrap_with=base) as so:
            ass=heavyass(h)
            if not so.solve(assumptions=ass):continue
            localtop=top
            for v in tests:
                c,k=euler(h,u,v)
                enc=Enc(localtop)
                root=enc.le(c,-1-k)
                so.append_formula(enc.cl)
                localtop=enc.top
                if so.solve(assumptions=ass+[root]):
                    ok[v].append(h)
    for v,hh in ok.items():
        print('u,v lower bounds:',u,v,'surviving heavy-line orbits:',len(hh),
              'support histogram:',sorted(Counter(sum(b>0 for b in h) for h in hh).items()),
              'examples:',[[(name(s),b) for s,b in zip(lines,h) if b] for h in hh[:4]],flush=True)
    print('elapsed seconds:',round(time.monotonic()-start,2),flush=True)
```
