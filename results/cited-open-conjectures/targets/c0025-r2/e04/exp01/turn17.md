```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
from random import Random
import numpy as np
from sympy import Matrix, mobius, totient
from sympy.matrices.normalforms import hermite_normal_form

# 3.Suz:2 in Co1 is the normalizer of the scalar cube roots on the
# complex Leech lattice. A lift either commutes with omega or conjugates
# omega to its inverse. In the first case each rational cyclotomic factor
# Phi_m with 3 not dividing m has even multiplicity (its field is
# disjoint from Q(omega)). In the second case the square commutes, and
# 1+2*omega, which is invertible, conjugates the lift to its negative.
G,H=4157776806543360000,42305421312000
E=np.eye(24,dtype=np.int64)
J=8*E
pol=sum(1<<j for j in (11,9,7,6,5,1,0))
bs=[(pol<<j)|((pol.bit_count()%2)<<23) for j in range(12)]
code={0}
for w in bs:
    code |= {x^w for x in code}
def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b
octads=sorted(w for w in code if w.bit_count()==8)
gen=[8*E[0]]+[4*(E[i]-E[0]) for i in range(1,24)]
gen += [np.array([2*((w>>j)&1) for j in range(24)]) for w in bs]
gen += [np.ones(24,dtype=np.int64)-4*E[0]]
Bm=hermite_normal_form(Matrix(np.array(gen).T))
B=np.array(Bm,dtype=np.int64)
Bi=np.array(8*Bm.inv(),dtype=np.int64)
assert abs(Bm.det())==2**36 and np.array_equal(Bi@B,J)
short=[]
for i,j in combinations(range(24),2):
    for s in (-4,4):
        short.append(4*E[i]+s*E[j])
for o in octads:
    ii=list(bits(o))
    for a in range(0,256,2):
        if not a.bit_count()%2:
            w=np.zeros(24,dtype=np.int64)
            w[ii]=[-2 if a>>k&1 else 2 for k in range(8)]
            short.append(w)
for a in sorted(code):
    w=np.array([-1 if a>>i&1 else 1 for i in range(24)])
    for k in range(24):
        u=w.copy()
        u[k]*=-3
        if u[0]>0:
            short.append(u)
V=np.array(short,dtype=np.int16)
assert V.shape==(98280,24)
v=4*(E[22]-E[23])
near=V[np.abs(V@v)==16].copy()
near[near@v==-16]*=-1
L=np.array([2*u-v for u in near if tuple(u)<tuple(v-u)],dtype=np.int16)
assert L.shape==(2300,24)
sxt=[0xc00003,0xc210,0x13040,0x60028,0x100904,0x280480]
A=-2*E
for o in sxt:
    ii=list(bits(o))
    A[np.ix_(ii,ii)]+=1
A[list(bits(sxt[0])),:]*=-1
Dsign=8*np.diag([-1 if 0xc00571>>i&1 else 1 for i in range(24)])
def mul(x,y):
    z=x@y
    assert not (z%8).any()
    return z//8
def powers(x):
    a=[J]
    while True:
        t=mul(a[-1],x)
        if np.array_equal(t,J) or np.array_equal(t,-J):
            return a,int(t[0,0]//8)
        a.append(t)
        assert len(a)<=150
def tracekey(a,sg):
    d=len(a)
    tr=[int(t.trace()) for t in a]
    return (d,min(tuple(s**(i%2)*sg**((e*i//d)%2)*tr[e*i%d]
                        for i in range(1,d+1)) for e in range(1,d+1)
                  if gcd(e,d)==1 for s in (1,-1)))
@lru_cache(None)
def divs(n):
    return tuple(i for i in range(1,n+1) if n%i==0)
@lru_cache(None)
def ram(m,k):
    return sum(t*int(mobius(m//t)) for t in divs(gcd(m,k)))
@lru_cache(None)
def factors(tr):
    n=len(tr)
    ans={}
    for m in divs(n):
        a=sum(t*ram(m,k%m) for k,t in enumerate(tr))
        b=n*int(totient(m))
        assert a>=0 and a%b==0
        if a:
            ans[m]=a//b
    assert sum(int(totient(m))*k for m,k in ans.items())==24
    return ans
def eisenstein_possible(a,sg):
    tr=tuple(int(x.trace())//8 for x in a)
    if sg==-1:
        tr+=tuple(-t for t in tr)
    linear=lambda t:all(m%3==0 or k%2==0 for m,k in factors(t).items())
    if linear(tr):
        return True
    if len(tr)%2 or any(tr[k] for k in range(1,len(tr),2)):
        return False
    return linear(tr[::2])
def fixed(VV,x):
    ans=0
    for s in (1,-1):
        vv=VV
        for row in sorted(x-s*J,key=np.count_nonzero,reverse=True):
            if np.any(row) and len(vv):
                vv=vv[vv@row.astype(np.int16)==0]
        ans+=len(vv)
    return ans

pg=[[8,2,1,6,14,13,3,9,0,7,21,11,12,5,4,19,16,17,18,15,20,10,22,23],
    [6,1,3,2,10,5,0,7,8,11,4,9,16,13,18,15,12,21,14,20,19,17,22,23],
    [13,16,9,0,10,1,2,19,4,21,3,8,15,11,18,5,14,6,12,17,20,7,22,23],
    [21,10,14,16,8,18,12,19,4,15,1,20,6,17,2,9,3,13,5,7,11,0,23,22]]
hg=[8*E[:,p].T for p in pg]+[Dsign,4*A]
hg=[(-x if np.array_equal(x@v,-8*v) else x) for x in hg]
assert all(np.array_equal(x@v,8*v) and not (Bi@x@B%64).any() for x in hg)
def walker(gs,rng):
    pool=(gs+[x.T for x in gs])*3
    def step():
        i,j=rng.sample(range(len(pool)),2)
        pool[j]=mul(pool[j],pool[i] if rng.randrange(2) else pool[i].T)
        return pool[j]
    for _ in range(300):
        step()
    return step

# Turn 12: H-rational classes in the high-mass orders, bundled only by
# observables (order, fixed perpendicular-pair lines, fixed short lines).
# For every distinct bad trace signature in a bundle, at least one full
# rational class is bad. Charge only the smallest possible weights.
data={
  9:[(54,1,2,9)],10:[(120,1,0,5),(60,1,4,10),(40,1,2,4)],
  11:[(11,1,1,6)],12:[(48,1,3,6),(96,1,1,4),(288,1,5,7),(288,1,1,6),
                         (96,1,1,3),(48,1,1,7),(288,1,5,4),(864,1,1,3)],
  14:[(56,1,4,5),(28,2,0,5)],15:[(30,2,0,2),(30,1,1,3)],
  16:[(32,1,0,2),(32,1,2,2)],18:[(18,1,2,3)],
  20:[(20,1,0,1),(20,1,0,2)],23:[(23,2,0,1)],
  24:[(24,1,1,1),(24,1,1,2)],28:[(28,1,0,1)],30:[(30,2,0,2),(30,1,1,1)]}
bundles=defaultdict(list)
for d,ls in data.items():
    for c,s,f,k in ls:
        bundles[d,f,k].append(F(s,c*k))
bad=defaultdict(set)
checked=set()
walk=walker(hg,Random(1117))
for _ in range(1300):
    x=walk()
    a,sg=powers(x)
    d=len(a)
    if d not in data:
        continue
    key=tracekey(a,sg)
    if key not in checked and not eisenstein_possible(a,sg):
        checked.add(key)
    if key not in checked:
        continue
    # If all classes of this order are already charged, skip the expensive counts.
    if sum(len(s) for (e,f,k),s in bad.items() if e==d)==len(data[d]):
        continue
    f=fixed(L,x)
    relevant=[(e,t,k) for e,t,k in bundles if (e,t)==(d,f)]
    if all(key in bad[b] or len(bad[b])==len(bundles[b]) for b in relevant):
        continue
    k=fixed(V,x)
    b=d,f,k
    assert b in bundles
    bad[b].add(key)
    assert len(bad[b])<=len(bundles[b])
line_contrib=Counter()
for b,ss in bad.items():
    line_contrib[b[0]]+=sum(sorted(bundles[b])[:len(ss)],F())
print("3.Suz:2 rejected short-line-visible mass by order",
      {d:str(m) for d,m in sorted(line_contrib.items()) if m},flush=True)

# Recreate the no-mod-2-fixed candidates with precisely the walk and
# insertion order of run 15; use only orders for which every candidate
# in that run had its centralizer and power normalizer certified.
gg=[8*E[p] for p in (list(range(1,23))+[0,23],
    [23]+[(-pow(j,-1,23))%23 for j in range(1,23)]+[0],
    [0,3,2,1,19,5,13,18,8,9,10,11,12,6,17,22,20,14,7,4,16,23,15,21])]+[4*A,Dsign]
bw=2**np.arange(24,dtype=np.int64)
def nofixed(x):
    z=Bi@x.T@B
    assert not (z%64).any()
    piv={}
    for w in (((z//64-E)%2)@bw).tolist():
        while w:
            i=w.bit_length()-1
            if i not in piv:
                piv[i]=w
                break
            w^=piv[i]
        else:
            return False
    return True
walk=walker(gg,Random(8924325))
cand={}
for _ in range(2600):
    x=walk()
    if nofixed(x):
        a,sg=powers(x)
        key=tracekey(a,sg)
        if key not in cand:
            cand[key]=(a,sg)
            for e in range(2,len(a)):
                if len(a)%e==0 and nofixed(a[e]):
                    b,sg2=powers(a[e])
                    cand.setdefault(tracekey(b,sg2),(b,sg2))
weights={60:[F(1,60)],42:[F(1,84)],40:[F(1,40)],39:[F(2,39)],36:[F(1,36)],
         35:[F(1,35)],33:[F(1,33)],30:[F(1,60),F(1,120),F(1,60)],
         28:[F(1,28)],26:[F(1,52)],21:[F(1,252),F(1,63)],14:[F(1,168)],13:[F(1,156)]}
nofix_contrib=Counter()
for d,ws in weights.items():
    group=[(a,s) for (e,_),(a,s) in cand.items() if e==d]
    assert len(ws)==len(group)
    howmany=sum(not eisenstein_possible(a,s) for a,s in group)
    nofix_contrib[d]=sum(sorted(ws)[:howmany],F())
print("3.Suz:2 rejected no-mod2-fixed mass by order",
      {d:str(m) for d,m in sorted(nofix_contrib.items()) if m})
lb=sum(line_contrib.values())+sum(nofix_contrib.values())
print("Co1 / 3.Suz:2: D >=",G*lb,"delta >=",lb,"margin >=",G*(325*lb-89),
      "EXCLUDED" if 325*lb>=89 else "UNRESOLVED")

# Correct the distinction between the derived and full orthogonal group.
omega8=2**12*(2**4-1)*(2**2-1)*(2**4-1)*(2**6-1)
assert omega8==174182400 and G%(512*omega8)==0
ds=(11,13,22,23,26,33,35,39)
lb=sum(map(F,("1/66","1/156","1/22","2/23","1/52","1/33","1/35","2/39")))
print("Co1 / 2^(1+8).Omega8+(2): |H|",512*omega8,"missed orders",ds,
      "D >=",G*lb,"delta >=",lb,"margin >=",G*(325*lb-89))
```
