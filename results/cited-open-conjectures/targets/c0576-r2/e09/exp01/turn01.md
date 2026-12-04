```python
from pathlib import Path
src = r'''
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb, gcd

E = 255
bits = range(8)
pc = int.bit_count
sub = lambda x,y: (x & y) == x
def mask(s): return sum(1 << (int(i)-1) for i in s)
def name(x): return ''.join(str(i+1) for i in bits if x>>i&1) or '-'
lines = {mask([i,j,i^j]) for i,j in combinations(range(1,8),2)}
def primal(x): return min(pc(x), 2 if x in lines else 3)
rk = [pc(x)-3+primal(E^x) for x in range(256)]
cl = [sum(1<<i for i in bits if rk[x|1<<i]==rk[x]) for x in range(256)]
fl = [x for x in range(256) if cl[x]==x]
lev = [[x for x in fl if rk[x]==j] for j in range(6)]
var = sum(lev[2:],[])
proper = [x for x in fl if x not in (0,E)]
intervals = [(p,b) for p in fl for b in fl if p!=b and sub(p,b)]
@lru_cache(None)
def between(p,b): return tuple(f for f in proper if f!=p and f!=b and sub(p,f) and sub(f,b))
def perm(u,v,w):
    img = [0,u,v,u^v,w,u^w,v^w,u^v^w,8]
    return tuple(sum(1<<(img[i+1]-1) for i in bits if x>>i&1) for x in range(256))
aut = [perm(u,v,w) for u,v,w in permutations(range(1,8),3) if u^v!=w]
@lru_cache(None)
def anchors(rs):
    out=[]
    for f in fl:
        xs=tuple(f&r for r in rs)
        js=tuple(cl[f|r] for r in rs)
        if max(map(rk.__getitem__,xs))<=2 and all(u&v==f for u,v in combinations(js,2)):
            out.append((f,xs,js))
    return out
def triples():
    seen=set(); keep=[]; total=0
    for rs in combinations(lev[3],3):
        if rs in seen or any(cl[u|v]!=E for u,v in combinations(rs,2)): continue
        orb={tuple(sorted(g[r] for r in rs)) for g in aut}
        seen.update(orb); total+=1
        ac=anchors(rs)
        assert ac
        if all(rk[x]==2 for _,xs,_ in ac for x in xs): keep.append(rs)
    assert (len(seen),total,len(keep))==(7322,61,19)
    return keep
# Each multiplication removes coefficients on the current flag using J.
# Difference-block masses are linear in the heights, so keep that linear
# form for the fourth multiplication rather than evaluating a quartic.
@lru_cache(None)
def steps(flag):
    ch=(0,)+flag+(E,)
    moves=[]
    for i,(p,b) in enumerate(zip(ch,ch[1:])):
        for f in between(p,b):
            # Previous blocks together carry z(p); current block places its
            # whole increment on its least element. Later blocks miss f.
            pick = b if (f & ((b^p)&-(b^p))) else p
            moves.append((flag[:i]+(f,)+flag[i:],pick,f))
    return tuple(moves)
def curve(ds):
    coeff={():1}
    for z in ds:
        nxt=defaultdict(int)
        for flag,t in coeff.items():
            for new,p,f in steps(flag):
                nxt[new]+=t*(z[p]-z[f])
        coeff={f:t for f,t in nxt.items() if t}
    c=Counter()
    for flag,t in coeff.items():
        for _,p,f in steps(flag):
            c[p]+=t; c[f]-=t
    return {f:c[f] for f in var if c[f]}
def dot(c,z): return sum(n*z[f] for f,n in c.items())
def heights(fn): return tuple(fn(f) for f in range(256))
amp=heights(lambda f:comb(pc(f),2))
def nullcut(z):
    for k in (3,2,1,0):
        c=curve([z]*k+[amp]*(3-k))
        if dot(c,amp)>0:
            assert dot(c,z)==0
            return k,c
    raise AssertionError
def primitive(c):
    d=gcd(*c.values())
    return {f:n//d for f,n in c.items()}
def fmt(c): return [(name(f),n) for f,n in c.items()]
if __name__=='__main__':
    keep=triples()
    print('flat counts',list(map(len,lev)),'strict intervals',len(intervals))
    print('19 representatives (R / anchor / orbit size):')
    for rs in keep:
        print('/'.join(map(name,rs)),','.join(name(f) for f,_,_ in anchors(rs)),len({tuple(sorted(g[r] for r in rs)) for g in aut}))
    A=mask('124'); rs=list(map(mask,['123','145','246']))
    fam=[heights(lambda f,q=q:q*max(0,pc(f&A)-1)+(3-q)*sum(sub(r,f) for r in rs)+(q-1)*(f==E)) for q in (1,2,3)]
    Z=heights(lambda f:3*max(0,pc(f&A)-1)+2*sub(rs[-1],f))
    T=mask('1234'); R=rs[0]
    Z2=heights(lambda f:4*sub(R,f)+4*sub(T,f))
    print('Chow boundary volumes',[dot(curve([z]*3),z) for z in fam+[Z,Z2]])
    for z in (Z,Z2):
        k,c=nullcut(z)
        print('k, A.C, Z.C, primitive big cut >=1:',k,dot(c,amp),dot(c,z),fmt(primitive(c)))
'''
path = Path('kv_8_fano_curve_v1.py')
if path.exists():
    assert path.read_text()==src
else:
    path.write_text(src)
exec(compile(src,str(path),'exec'))
```
