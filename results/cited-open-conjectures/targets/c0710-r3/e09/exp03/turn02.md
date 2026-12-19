```python
from itertools import combinations
from functools import reduce, lru_cache
from math import gcd, prod, isqrt

class Basis:
    def __init__(self): self.rows = {}
    def add(self, x):
        while x:
            k = x.bit_length()-1
            if k not in self.rows:
                self.rows[k] = x
                return True
            x ^= self.rows[k]
        return False
    def __len__(self): return len(self.rows)

def xor(seq): return reduce(int.__xor__, seq, 0)
def local(v,p):
    assert v
    if p == -1: return int(v<0)
    k=0
    while v%p==0:
        k ^= 1
        v //= p
    if p==2:
        u=v%8
        return k | (2*int(u in (3,7))) | (4*int(u in (3,5)))
    return k | (2*int(pow(v%p,(p-1)//2,p)==p-1))

def hilb(a,b,p):
    if p==-1: return a&b
    j,k=a&1,b&1
    s,t=(a>>1)&1,(b>>1)&1
    if p==2: return (s&t) ^ (j&(b>>2)) ^ (k&(a>>2))
    return (j&t) ^ (k&s) ^ ((p%4==3)&j&k)

def branch(e,j):
    return [e[j]-z if z!=e[j] else prod(z-w for w in e if w!=z) for z in e]

def run(B,c,K,e,S):
    n=len(e); g=n//2
    P=[-1]+S; L=len(P)
    constraints=Basis()
    print("genus",g,"global ambient dimension",(n-1)*L)
    for p in P:
        d=1 if p==-1 else 3 if p==2 else 2
        mask=(1<<d)-1
        loc=Basis()
        target=g if p==-1 else 3*g if p==2 else 2*g
        lc=lru_cache(None)(lambda v:local(v,p))
        def push(v):
            assert not xor(v)
            loc.add(sum(w<<(d*j) for j,w in enumerate(v)))
        for j in range(n): push(list(map(lc,branch(e,j))))
        if p>0 and len(loc)<target:
            maxord=0
            for z,w in combinations(e,2):
                v=z-w; k=0
                while v%p==0: k+=1; v//=p
                maxord=max(maxord,k)
            for k in range(-4,maxord+6):
                if len(loc)==target: break
                D=p**max(0,-k); A=p**max(0,k)
                for z in e:
                    if len(loc)==target: break
                    for u in range(1,65 if p==2 else 2*p+1):
                        if u%p==0: continue
                        x=D*z+A*u
                        v=[(x-D*w)*D for w in e]
                        if 0 in v: continue
                        V=list(map(lc,v))
                        if xor(V)==0: push(V)
        assert len(loc)<=target
        sg=list(map(lc,P))
        old=len(constraints)
        for row in loc.rows.values():
            # Kummer coordinates have square product; the last coordinate
            # is determined by the others. Pairing is the sum of Hilbert symbols.
            r=[(row>>(d*j))&mask for j in range(n)]
            eq=sum(hilb(h,r[j]^r[-1],p) << (j*L+k)
                   for j in range(n-1) for k,h in enumerate(sg))
            constraints.add(eq)
        print("place",p,"local image certified",len(loc),"/",target,
              "new independent constraints",len(constraints)-old)
    upper=(n-1)*L-len(constraints)-(n-1)
    def glob(v):
        assert v
        r=int(v<0); v=abs(v)
        for j,p in enumerate(S,1):
            while v%p==0: r ^= 1<<j; v//=p
        assert isqrt(v)**2==v
        return r
    rat=Basis()
    def rational(v):
        r=list(map(glob,v))
        assert not xor(r)
        a=sum(w<<(j*L) for j,w in enumerate(r[:-1]))
        assert all((a&eq).bit_count()%2==0 for eq in constraints.rows.values())
        return rat.add(a)
    for j in range(n): rational(branch(e,j))
    print("dimension of torsion Kummer images",len(rat))
    # A *lower* rank bound must also account for rational 4-torsion:
    # dim J(Q)/2 = rank + 2g independently of higher torsion.
    points=[]
    if rational([-z for z in e]): points.append((1,0))
    total=0
    for v in range(1,401):
        for u in range(-1200,1201):
            if gcd(u,v)!=1: continue
            h=prod(u-b*v for b in B)
            if h<=0 or h%16 not in (0,1,4,9) or isqrt(h)**2!=h: continue
            total+=1
            den=u-c*v
            if rational([(K*v-den*z)*den for z in e]): points.append((u,v))
    print("nonbranch affine t hits",total,"independent additions t=(u,v)",points)
    print("certified rank interval",max(0,len(rat)-(n-1)),upper,flush=True)

run((1,3,22,25,48,55),25,30360,(-10120,-1380,-1265,1012,1320),
    [2,3,5,7,11,13,19,23,47])
run((0,1,3,11,22,25,32,36),11,17787000,
    (-2223375,-1778700,-1617000,711480,847000,1270500,1617000),
    [2,3,5,7,11,19,29,31])
```
