```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver

def mask(s): return sum(1<<(int(x)-1) for x in s)
def sub(s,t): return s&t==s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1)
A,B=map(mask,('15','37')); E=255
pt=[1<<i for i in range(8)]
L=[s for s in range(256) if s.bit_count()==2]
pair=list(map(mask,('15','26','37','48')))
Q=[i|j for i,j in combinations(pair,2) if i|j!=A|B]
H=sorted(Q+[s for s in range(256) if s.bit_count()==3 and not any(sub(s,t) for t in Q)])
F=[0]+pt+L+H+[E]; ll=[l for l in L if l not in (A,B)]; var=ll+H
ids={(s,j):2+3*i+j-1 for i,s in enumerate(var) for j in (1,2,3)}
clauses=[[1]]+[[-ids[s,j+1],ids[s,j]] for s in var for j in (1,2)]
inc={s:[h for h in H if sub(s,h)] for s in L}
near={t:inc[t] for t in (A,B)}
rem={t:[s for s in ll if not set(inc[s])&set(near[t])] for t in (A,B)}
class Enc:
    def __init__(self):
        self.top=max(ids.values()); self.cl=clauses[:]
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
            self.top+=1; r=self.top
            if p!=1:self.cl.append([-r,p])
            if q==-1:self.cl.append([-r,-x])
            elif q!=1:self.cl.append([-r,-x,q])
            return r
        rt=go(0,b);go.cache_clear()
        return rt
    def add(self,c,b):self.cl.append([self.le(c,b)])
def ass(s,z):
    return ([ids[s,z]] if z else [])+([-ids[s,z+1]] if z<3 else [])
def val(m,s):return sum(ids[s,j] in m for j in (1,2,3))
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
    return enc
group=[]
for ot in range(2):
    order=[0,3,2,1] if ot else [0,1,2,3]
    for flip in product(range(2),repeat=4):
        ip=[1<<(order[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        group.append([ll.index(sum(ip[i] for i in range(8) if s>>i&1)) for s in ll])
def has(h):
    return sum((ass(s,b) if b else [-ids[s,2]] for s,b in zip(ll,h)),[])
prof=[]
with Solver(name='g4',bootstrap_with=base(None,None).cl) as so:
    while so.solve():
        m=set(so.get_model());h=tuple(max(0,val(m,s)) if ids[s,2] in m else 0 for s in ll)
        orb={tuple(h[i] for i in p) for p in group};prof.append(min(orb))
        for t in orb:so.add_clause([-x for x in has(t)])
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
def volume(z,u,v):
    b={s:z.get(s,0) for s in L};b[A]=u;b[B]=v
    c={s:z[s]+u*sub(A,s)+v*sub(B,s) for s in H};a=u+v+3
    return a**3-sum(x**3 for x in c.values())+sum(
        (len(inc[s])-1)*x**3-3*(a+(len(inc[s])-1)*x-sum(c[h] for h in inc[s]))*x*x
        for s,x in b.items())
# Test the square-zero escape strip first, without assuming that bigness
# gives strict positivity after principal truncation. For each p in B,
# Y_B=sum_{F containing p but not B}x_F. Thus D²Y_B=0 forces D²x_H=0
# whenever H meets B in exactly one point, since nef intersection degrees
# on every star are nonnegative. In rank 3, D²x_H=c(H)^2-sum_{l in H}b(l)^2.
u=3
enc=base(3,None)
target={mask(s):3 for s in ('16','2367','25')}
for s in near[B]+rem[B]:enc.cl.extend([[i] for i in ass(s,target.get(s,0))])
for h in H:
    if (h&B).bit_count()!=1:continue
    k=u*sub(A,h); co=Counter({ids[h,j]:2*k+2*j-1 for j in (1,2,3)})
    for s in ll:
        if sub(s,h):
            for j in (1,2,3):co[ids[s,j]]-=2*j-1
    # k^2 cancels the marked-line square when A is inside h.
    enc.add(co,0);enc.add({i:-x for i,x in co.items()},0)
hist=Counter()
with Solver(name='g4',bootstrap_with=enc.cl) as so:
    # Block only the numerically relevant projection: all lines, all planes
    # on a positive line, all planes containing A, and the cubic heights
    # on the others. A cube distinguishes even a height-one plane, so use
    # all plane heights unless a model-independent upper bound suffices.
    while so.solve() and sum(hist.values())<20000:
        m=set(so.get_model()); z={s:val(m,s) for s in var}
        bb={s:z.get(s,0) for s in L};bb[A]=3
        # Maximize V(3,0) over each free plane independently for fixed b,
        # using only its exact lower bound from [p,H] and upper bound 3.
        vmax=6**3+sum(-2*(len(inc[s])-1)*b**3-18*b*b for s,b in bb.items())
        for h in H:
            shift=3*sub(A,h)
            demand=max(sum(bb[s] for s in L if sub(p,s) and sub(s,h)) for p in pt if sub(p,h))
            values=[c for c in range(shift,shift+4) if c>=demand]
            if h in near[B]:values=[target.get(h,0)]
            if (h&B).bit_count()==1:
                values=[c for c in values if c*c==sum(bb[s]**2 for s in L if sub(s,h))]
            assert values
            w=sum(bb[s]**2 for s in L if sub(s,h))
            vmax+=max(3*w*c-c**3 for c in values)
        hist[vmax]+=1
        so.add_clause([-i for s in ll for i in ass(s,z[s])])
    print('square-zero representative; upper bound on V for each labeled line profile:',
          sorted(hist.items()),'exhausted:',not so.solve(),flush=True)

# For fixed small integer marks, use every partition row, then the
# non-strict square bounds on both restrictions. No Euler-slope cut or
# strict square assumption is made in this finite-pair test.
for u,v in [(u,v) for u in range(2,6) for v in range(u,max(u,9-u)+1)]:
    enc=base(u,v)
    for t,w in [(A,v),(B,u)]:
        enc.add({ids[s,j]:2*j-1 for s in near[t]+rem[t] for j in (1,2,3)},9+6*w)
    surv=0; sample=[]
    for h in prof:
        with Solver(name='g4',bootstrap_with=enc.cl) as so:
            if not so.solve(assumptions=has(h)):continue
            co,k=euler(h,u,v);prev=len(enc.cl);top=enc.top
            rt=enc.le(co,-1-k);so.append_formula(enc.cl[prev:]);del enc.cl[prev:];enc.top=top
            if so.solve(assumptions=has(h)+[rt]):
                surv+=1
                m=set(so.get_model());z={s:val(m,s) for s in var}
                sample.append(volume(z,u,v))
    print('fixed marks',u,v,'packing and Euler surviving orbits',surv,
          'sample volumes',sorted(Counter(sample).items()),flush=True)
```
