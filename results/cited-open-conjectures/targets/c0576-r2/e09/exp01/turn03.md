```python
from pathlib import Path
src = r'''
from itertools import combinations, permutations
from collections import Counter, defaultdict, deque
from functools import lru_cache, reduce
from math import comb, gcd, log2
import time

E=255
pc=int.bit_count
sub=lambda f,g:f&g==f
def mask(s): return sum(1<<(int(i)-1) for i in s)
def name(f): return ''.join(str(i+1) for i in range(8) if f>>i&1) or '-'
lines={mask([i,j,i^j]) for i,j in combinations(range(1,8),2)}
rk=[pc(f)-3+min(pc(E^f),2 if E^f in lines else 3) for f in range(256)]
cl=[sum(1<<i for i in range(8) if rk[f|1<<i]==rk[f]) for f in range(256)]
fl=[f for f in range(256) if cl[f]==f]
lev=[[f for f in fl if rk[f]==k] for k in range(6)]
L,R,H=lev[2:5]
var=L+R+H+[E]
intervals=[(p,b) for p in fl for b in fl if p!=b and sub(p,b)]
@lru_cache(None)
def mid(p,b):return tuple(f for f in fl if f!=p and f!=b and sub(p,f) and sub(f,b))
def perm(u,v,w):
    img=(u,v,u^v,w,u^w,v^w,u^v^w,8)
    return tuple(sum(1<<(img[i]-1) for i in range(8) if f>>i&1) for f in range(256))
aut=[perm(u,v,w) for u,v,w in permutations(range(1,8),3) if u^v!=w]
@lru_cache(None)
def anchors(rs):
    ans=[]
    for f in fl:
        xs=tuple(f&r for r in rs); js=[cl[f|r] for r in rs]
        if max(rk[x] for x in xs)<=2 and all(u&v==f for u,v in combinations(js,2)): ans.append((f,xs))
    return ans
def triples():
    seen=set(); keep=[]
    for rs in combinations(R,3):
        if rs in seen or any(cl[u|v]!=E for u,v in combinations(rs,2)):continue
        seen.update(tuple(sorted(g[r] for r in rs)) for g in aut)
        ac=anchors(rs)
        assert ac
        if all(rk[x]==2 for _,xs in ac for x in xs): keep.append(rs)
    assert len(keep)==19 and len(seen)==7322
    return keep
def cases():
    for rs in triples():
        stab=[g for g in aut if {g[r] for r in rs}==set(rs)]
        for hs in [(3,3,3)]+sorted(set(permutations((3,3,4)))):
            if hs!=min(tuple(hs[rs.index(g[r])] for r in rs) for g in stab):continue
            stab2=[g for g in stab if all(hs[i]==hs[rs.index(g[r])] for i,r in enumerate(rs))]
            for t in H:
                if t==min(g[t] for g in stab2):yield rs,hs,t
def bounds(case):
    rs,hs,t=case
    lo=[0]*256;hi=[0]*256
    for f in var:hi[f]=6
    lo[E]=hi[E]=8;lo[t]=6
    for r,h in zip(rs,hs):lo[r]=hi[r]=h
    for _,xs in anchors(rs):
        for x in xs:lo[x]=max(lo[x],sum(hs)-8)
    return lo,hi
def row(terms,rhs=0):
    c=Counter()
    for f,m in terms:
        if rk[f]>=2:c[f]+=m
    return tuple(sorted((f,m) for f,m in c.items() if m)),rhs
def packs():
    rows=set()
    for p,b in intervals:
        rows.add(row([(b,1),(p,-1)]))
        m=[f for f in mid(p,b) if rk[f]>=2]
        def extend(i,used,sel,join):
            for j in range(i,len(m)):
                f=m[j];delta=f^p
                if used&delta:continue
                s=sel+(f,);u=join|f
                if len(s)>=2 and cl[u]==b:
                    rows.add(row([(b,1),(p,len(s)-1)]+[(g,-1) for g in s]))
                extend(j+1,used|delta,s,u)
        extend(0,0,(),p)
    return sorted(rows)
@lru_cache(None)
def steps(flag):
    moves=[];ch=(0,)+flag+(E,)
    for i,(p,b) in enumerate(zip(ch,ch[1:])):
        bit=(b^p)&-(b^p)
        for f in mid(p,b):moves.append((flag[:i]+(f,)+flag[i:],b if f&bit else p,f))
    return moves
def curve(ds):
    c={():1}
    for z in ds:
        nxt=defaultdict(int)
        for flag,t in c.items():
            for nf,p,f in steps(flag):nxt[nf]+=t*(z[p]-z[f])
        c={f:t for f,t in nxt.items() if t}
    last=Counter()
    for flag,t in c.items():
        for _,p,f in steps(flag):last[p]+=t;last[f]-=t
    return {f:last[f] for f in var if last[f]}
amp=[comb(pc(f),2) for f in range(256)]
def dot(c,z):return sum(m*z[f] for f,m in c.items())
def pencils():
    rows=set();seen=set();nz=0
    ds={l:[int(sub(l,f)) for f in range(256)] for l in L}
    for ls in combinations(L,3):
        if ls in seen:continue
        orb={tuple(sorted(g[l] for l in ls)) for g in aut};seen.update(orb)
        c=curve([ds[l] for l in ls])
        if not c:continue
        z=[sum(ds[l][f] for l in ls) for f in range(256)]
        # Check the proposed null-divisor construction itself, not just
        # pencil square-zero. All summands have interval mass witnesses.
        c3=curve([z]*3)
        assert c3=={f:6*v for f,v in c.items()} and dot(c3,z)==0 and dot(c3,amp)>0
        nz+=len(orb);d=gcd(*c.values())
        for g in aut:rows.add(row([(g[f],v//d) for f,v in c.items()],1))
    return sorted(rows),nz
class Prop:
    def __init__(self,rows):
        self.rows=rows;self.touch=defaultdict(list)
        for i,(cs,_) in enumerate(rows):
            for f,m in cs:self.touch[f].append(i)
    def run(self,lo,hi,init=None):
        rows=self.rows;q=deque(range(len(rows)) if init is None else init);queued=set(q)
        while q:
            i=q.popleft();queued.discard(i)
            cs,rhs=rows[i]
            slack=sum(m*(hi[f] if m>0 else lo[f]) for f,m in cs)-rhs
            if slack<0:return False
            for f,m in cs:
                if m>0:
                    v=hi[f]-slack//m
                    if v<=lo[f]:continue
                    lo[f]=v
                else:
                    v=lo[f]+slack//(-m)
                    if v>=hi[f]:continue
                    hi[f]=v
                for j in self.touch[f]:
                    if j not in queued:q.append(j);queued.add(j)
        return True
# Exact interval lower bound on Euler from point, line and plane blowups.
RH={r:[h for h in H if sub(r,h)] for r in R}
LR={l:[r for r in R if sub(l,r)] for l in L}
LH={l:[h for h in H if sub(l,h)] for l in L}
LRH={(l,h):[r for r in LR[l] if sub(r,h)] for l in L for h in LH[l]}
def tri(x):return x*(x-1)//2
def mintri(x,y):return 0 if x<=1 and y>=0 else min(tri(x),tri(y))
def qlower(lo,hi):
    a=lo[E];q=comb(a-1,4)-sum(comb(hi[h],4) for h in H)
    for r in R:
        if hi[r]<3:continue
        hs=RH[r];s=1-a+sum(lo[h] for h in hs);tot=0;least=0 if lo[r]<3 else None
        for i in range(3,hi[r]+1):
            tot+=comb(i-1,2)*(s+i*(1-len(hs)))
            if i>=lo[r]:least=tot if least is None else min(least,tot)
        q+=least
    for l in L:
        if hi[l]<2:continue
        rs=LR[l];hs=LH[l];sx=-a+sum(lo[r] for r in rs);tx=-a+sum(hi[r] for r in rs)
        vs=[(lo[h]-sum(hi[r] for r in LRH[l,h]),hi[h]-sum(lo[r] for r in LRH[l,h]),len(LRH[l,h])-1) for h in hs]
        tot=0;least=0 if lo[l]<2 else None
        for i in range(2,hi[l]+1):
            u=i*(1-len(rs))+2
            top=max(tri(sx+u),tri(tx+u))
            top-=sum(mintri(x+i*n,y+i*n) for x,y,n in vs)
            tot-=(i-1)*top
            if i>=lo[l]:least=tot if least is None else min(least,tot)
        q+=least
    return q
'''
# Self-contained even if each execution has a fresh working directory.
path=Path('kv3_fano.py')
if not path.exists():path.write_text(src)
else:assert path.read_text()==src
exec(compile(src,str(path),'exec'))
import pickle
start=time.monotonic()
print('intervals',len(intervals),flush=True)
pack=packs();cuts,nz=pencils()
print('packing rows',len(pack),'nonzero pencil triples',nz,'primitive null-curve cuts',len(cuts),flush=True)
print('curve coefficient patterns',Counter(tuple(sorted(v for f,v in c)) for c,_ in cuts),flush=True)
# Check signs, including the plane-center terms, against the supplied boundary.
A=mask('124');rs=tuple(map(mask,('123','145','246')))
zs=[[q*max(0,pc(f&A)-1)+(3-q)*sum(sub(r,f) for r in rs)+(q-1)*(f==E) for f in range(256)] for q in (1,2,3)]
zs.append([3*max(0,pc(f&A)-1)+2*sub(rs[-1],f) for f in range(256)])
print('Euler consistency', [qlower(z,z) for z in zs],flush=True)
assert [qlower(z,z) for z in zs]==[23,13,0,-3]
cc=list(cases());prop=Prop(pack+cuts)
# Propagate baseline constraints once; for each branch queue changed coordinates only.
base_lo=[0]*256;base_hi=[6 if f in var else 0 for f in range(256)];base_lo[E]=base_hi[E]=8
assert prop.run(base_lo,base_hi)
alive=[];stats=Counter();examples={}
for ix,case in enumerate(cc):
    typ=tuple(sorted(case[1]));stats[typ,'total']+=1
    lo,hi=bounds(case)
    lo=[max(x,y) for x,y in zip(lo,base_lo)];hi=[min(x,y) for x,y in zip(hi,base_hi)]
    dirty={j for f in var if (lo[f],hi[f])!=(base_lo[f],base_hi[f]) for j in prop.touch[f]}
    if any(lo[f]>hi[f] for f in var) or not prop.run(lo,hi,dirty):continue
    stats[typ,'consistent']+=1
    lb=qlower(lo,hi)
    if lb>=0:continue
    stats[typ,'uncertain']+=1
    alive.append((case,lo,hi))
    ex=(sum(log2(hi[f]-lo[f]+1) for f in var),ix,lb,[(sum(hi[f]>=j for f in lev[k]),sum(lo[f]>=j for f in lev[k])) for k,j in [(2,2),(3,3),(4,4)]])
    if typ not in examples or ex<examples[typ]:examples[typ]=ex
print('orbit branch counts',sorted(stats.items()),'smallest unresolved boxes',examples,flush=True)
print('elapsed',round(time.monotonic()-start,2))
with open('kv3_fano_data.pkl','wb') as out:pickle.dump((pack,cuts,alive),out)
```
