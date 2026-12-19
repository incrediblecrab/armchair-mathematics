```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
from pysat.solvers import Solver

def mask(s): return sum(1 << (int(i)-1) for i in s)
def sub(s,t): return s&t == s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1)
A,B=map(mask,('15','37'))
E=255
pt=[1<<i for i in range(8)]
L=[s for s in range(256) if s.bit_count()==2]
pair=list(map(mask,('15','26','37','48')))
Q=[s|t for s,t in combinations(pair,2) if s|t!=A|B]
H=sorted(Q+[s for s in range(256) if s.bit_count()==3 and not any(sub(s,t) for t in Q)])
F=[0]+pt+L+H+[E]; ll=[s for s in L if s not in (A,B)]; var=ll+H
inc={s:[h for h in H if sub(s,h)] for s in L}
near={t:inc[t] for t in (A,B)}
rem={t:[s for s in ll if not set(inc[s])&set(near[t])] for t in (A,B)}
def clean(d):return tuple(sorted((s,k) for s,k in d.items() if k))

# Every certificate below is a sum of actual partition rows with unit
# multipliers. Keep the two mark coordinates (-1,-2) symbolic throughout.
def part(U,G,blocks):
    mid=[s for s in F if s!=U and s!=G and sub(U,s) and sub(s,G)]
    atoms=[s for s in mid if not any(t!=s and sub(t,s) for t in mid)]
    blocks=list(blocks)
    assert all(s in mid for s in blocks)
    assert all(not ((s^U)&(t^U)) for s,t in combinations(blocks,2))
    covered=0
    for s in blocks:covered|=s^U
    blocks.extend(s for s in atoms if not ((s^U)&covered))
    assert sum(s^U for s in blocks)==(G^U)
    d=Counter(blocks);d[G]-=1;d[U]-=len(blocks)-1
    return projected(d)
def projected(d):
    r=Counter({s:d[s] for s in var+[E] if d[s]})
    for i,t in [(-1,A),(-2,B)]:
        r[i]=sum(k for s,k in d.items() if sub(t,s))
    return r
def total(rows):
    c=Counter()
    for r in rows:c.update(r)
    return c
lower={s:part(0,s,[t for t in (A,B) if sub(t,s)]) for s in var}
assert all(clean(r)==((s,-1),) for s,r in lower.items())
upper={}; types=defaultdict(list)
for h in H:
    m=sorted([A,B],key=lambda t:(h&t).bit_count(),reverse=True)
    t,s=m; i,j=(h&t).bit_count(),(h&s).bit_count()
    if j==0 and i in (0,2):
        proof=[part(0,E,[h]+[k for k in m if h&k==0])]
    elif (i,j)==(2,1):
        proof=[part(h&s,E,[h,s])]
    elif (i,j)==(1,0):
        p=h&t
        proof=[part(p,E,[h,t,p|s])]
    else:
        assert (i,j)==(1,1)
        l=h&(A|B)
        proof=[part(l,E,inc[l])]
        for g in inc[l]:
            if g==h:continue
            marks=[t for t in (A,B) if sub(t,g)]
            proof.append(part(l&marks[0],g,[l,marks[0]]) if marks else part(0,g,[l]))
    d=total(proof)
    for k in var:
        if k!=h:
            assert d[k]>=0
            proof.extend([lower[k]]*d[k])
    assert clean(total(proof))==clean({h:1,E:-1})
    upper[h]=proof
    types[i,j].append(len(proof))
for l in ll:
    h=min((h for h in inc[l] if not sub(A,h) and not sub(B,h)),key=lambda h:len(upper[h]))
    upper[l]=upper[h]+[part(0,h,[l])]
    assert clean(total(upper[l]))==clean({l:1,E:-1})
print('Explicit unit-multiplier proofs of 0<=r(s)<=3 for all',len(upper),'coordinates.')
print('Plane intersection types (sorted sizes with marks): count / longest upper proof:',
      {k:(len(v),max(v)) for k,v in sorted(types.items())},flush=True)

pack=set()
for U,G in product(F,repeat=2):
    if U==G or not sub(U,G):continue
    mid=[s for s in F if s!=U and s!=G and sub(U,s) and sub(s,G)]
    def walk(rest,path):
        if not rest:
            d=Counter(path);d[G]-=1;d[U]-=len(path)-1
            r=projected(d)
            pack.add((tuple((s,r[s]) for s in var if r[s]),-3*r[E],-r[-1],-r[-2]))
            return
        i=rest&-rest
        for s in mid:
            q=s^U
            if q&i and sub(q,rest):walk(rest^q,path+[s])
    walk(G^U,[])
# Verify that every pencil constraint used earlier is literally a partition
# row. Thus the infinite strips need no separate rank-three positivity input.
ss=near[B]+rem[B]
for p in [B]+[p for p in pt if not sub(p,B)]:
    r=tuple((s,1) for s in var if s in ss and sub(p,s))
    assert (r,3,int(not sub(p,A)),0) in pack
print('All seven ordered-mark pencil budgets are original partition rows.',flush=True)

ids={(s,j):2+3*i+j-1 for i,s in enumerate(var) for j in (1,2,3)}
class Enc:
    def __init__(self,top=None):
        self.top=max(ids.values()) if top is None else top
        self.cl=([[1]]+[[-ids[s,j+1],ids[s,j]] for s in var for j in (1,2)] if top is None else [])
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
def base(u):
    en=Enc();bd={}
    for r,b,j,k in pack:
        if k or (u is None and j):continue
        z=b+(u or 0)*j
        if not r:assert z>=0
        else:bd[r]=min(bd.get(r,z),z)
    for r,z in bd.items():en.cl.append([en.le({ids[s,j]:q for s,q in r for j in (1,2,3)},z)])
    return en
def val(m,s):return sum(ids[s,j] in m for j in (1,2,3))
def ass(s,z):return ([ids[s,z]] if z else [])+([-ids[s,z+1]] if z<3 else [])
def has(h):return [x for s,b in zip(ll,h) for x in (ass(s,b) if b else [-ids[s,2]])]
group=[]
for ot in range(2):
    order=[0,3,2,1] if ot else [0,1,2,3]
    for flip in product(range(2),repeat=4):
        ip=[1<<(order[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        group.append({s:sum(ip[i] for i in range(8) if s>>i&1) for s in F})
prof=[]
with Solver(name='g4',bootstrap_with=base(None).cl) as so:
    while so.solve():
        m=set(so.get_model());h={s:val(m,s) if ids[s,2] in m else 0 for s in ll}
        orbit={tuple(h[g[s]] for s in ll) for g in group};prof.append(min(orbit))
        for t in orbit:so.add_clause([-i for i in has(t)])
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
mco={ids[s,j]:j-1 for s in ss for j in (2,3)}
for u,v in [(2,8),(3,7),(4,6),(5,6)]:
    be=base(u);en=Enc(be.top); neg=en.le({i:-k for i,k in mco.items()},-2-2*u)
    norb=nlab=0
    with Solver(name='g4',bootstrap_with=be.cl+en.cl+[[neg]]) as so:
        while so.solve():
            m=set(so.get_model());z={s:val(m,s) for s in ss}
            orbit={tuple(z[g[s]] for s in ss) for g in group}
            nlab+=len(orbit);norb+=1
            for t in orbit:so.add_clause([-i for s,b in zip(ss,t) for i in ass(s,b)])
    be.cl.append([be.le(mco,1+2*u)])
    best=None
    for h in sorted(prof):
        c,k=euler(h,u,v);loc=Enc(be.top)
        with Solver(name='g4',bootstrap_with=be.cl) as so:
            while True:
                al=has(h)
                if best is not None:
                    old=len(loc.cl);al.append(loc.le(c,best-1-k));so.append_formula(loc.cl[old:])
                if not so.solve(assumptions=al):break
                m=set(so.get_model());x=k+sum(w for i,w in c.items() if i in m)
                assert best is None or x<best
                best=x
    print('u, v0, sharp P(u,v0) lower bound for nonnegative slope, negative-slope restriction orbits/labeled:',
          u,v,best,norb,nlab,flush=True)
```
