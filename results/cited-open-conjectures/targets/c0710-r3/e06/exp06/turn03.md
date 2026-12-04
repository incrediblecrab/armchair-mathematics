```python
# Split 2-descent screen for a rank-one block. Use necessary local
# orthogonality conditions, so missing local generators weaken the bound.
import pickle
from itertools import combinations
from collections import Counter
from math import prod
from functools import lru_cache

src = r'''
from itertools import combinations
from math import prod
from functools import lru_cache

def insert(basis,v):
    while v:
        k=v.bit_length()-1
        if k not in basis:
            basis[k]=v
            return True
        v^=basis[k]
    return False

def primes(n):
    n=abs(n); d=2
    while d*d<=n:
        if n%d==0:
            yield d
            while n%d==0: n//=d
        d+=1
    if n>1: yield n

def model(T):
    L=prod(T[1:])
    return L,tuple(-L//i for i in T[1:])

def rank_bound(T):
    L,E=model(T)
    gens=(-1,)+tuple(sorted({2}|{p for a,b in combinations(T,2) for p in primes(b-a)}))
    m=len(gens)
    tors=[]
    for e in E:
        v=[e-f for f in E]
        v[E.index(e)]=prod(n for n in v if n)
        tors.append(tuple(v))
    tors.append(tuple(-e for e in E))   # the image of P+ - infinity
    eq={}
    loc=[]
    for p in gens:
        nbits=1 if p==-1 else 3 if p==2 else 2
        maxdim=2 if p==-1 else 6 if p==2 else 4
        sq={x*x%p for x in range(1,p)} if p>2 else set()
        @lru_cache(None)
        def sc(n):
            assert n
            if p==-1: return int(n<0)
            k=0
            while n%p==0: n//=p; k+=1
            if p==2:
                return ((k&1)<<2)|((((n*n-1)//8)&1)<<1)|(((n-1)//2)&1)
            return ((k&1)<<1)|int(n%p not in sq)
        def hil(a,b):
            if p==-1: return a&b
            if p==2:
                return ((a&b&1)^((a>>2)&(b>>1))^((b>>2)&(a>>1)))&1
            return (((a>>1)*(b>>1)*((p-1)//2))^((a>>1)*b)^((b>>1)*a))&1
        tab=[sum(hil(sc(g),z)<<j for j,g in enumerate(gens)) for z in range(1<<nbits)]
        local={}
        def add(vals):
            codes=[sc(v) for v in vals]
            if codes[0]^codes[1]^codes[2]^codes[3]^codes[4]: return
            packed=sum(x<<(j*nbits) for j,x in enumerate(codes))
            if insert(local,packed):
                # The fifth global coordinate is the product of the first four.
                insert(eq,sum((tab[codes[i]]^tab[codes[4]])<<(i*m) for i in range(4)))
        for v in tors: add(v)
        if p>0 and len(local)<maxdim:
            # X=z/4 also tests the shallow nonintegral disks at 2.
            fac=4 if p==2 else 1
            F=[fac*e for e in E]
            def vp(n):
                k=0
                while n%p==0: n//=p;k+=1
                return k
            depth=max(vp(a-b) for a,b in combinations(F,2))+ (6 if p==2 else 2)
            step=1
            for k in range(depth+1):
                for e in {f%(step*(8 if p==2 else p)) for f in F}|set(F):
                    for j in range(1,9 if p==2 else p):
                        z=e+j*step
                        if z not in F: add([z-f for f in F])
                        if len(local)==maxdim: break
                    if len(local)==maxdim: break
                if len(local)==maxdim: break
                step*=p
        assert len(local)<=maxdim
        loc.append((p,len(local)))
        sc.cache_clear()
    # Full rational two-torsion has dimension four.
    return 4*m-len(eq)-4,gens,len(eq),loc

def affine(T,p):
    squares={x*x%p for x in range(1,p)}
    return {t for t in range(p) if len({(t+i)%p in squares for i in T if (t+i)%p})<=1}
'''
with open("join57_rank.py","w") as f: f.write(src)
from join57_rank import rank_bound,affine
with open("join57_cache_v1.pkl","rb") as f:
    five,six,rows,images=pickle.load(f)

ref=(0,1,11,13,30,45)
print("reference descent",rank_bound(ref),flush=True)
freq=Counter(T for _,_,U,A,d,B in rows for T in (A,B))
bounds={}
for T in freq:
    bounds[T]=rank_bound(T)
print("distinct outer blocks",len(freq),"rank upper bounds",
      sorted(Counter(v[0] for v in bounds.values()).items()),flush=True)
ps=(7,11,13,17,19,23,29,31,37,41,43,47)
pairs=[]
for miss,_,U,A,d,B in rows:
    for side,T in enumerate((A,B)):
        if bounds[T][0]!=1: continue
        for p in ps:
            if len(set(i%p for i in A))<6 or len(set(i%p for i in B))<6: continue
            da=affine(A,p)
            db={(x-d)%p for x in affine(B,p)}
            if da and db and not da&db:
                pairs.append((miss,U,side,p,tuple(sorted(da)),tuple(sorted(db))))
print("joint-only finite-disk obstructions with rank <=1 on one side",len(pairs))
for row in pairs[:15]: print(row)
with open("join57_descent_v1.pkl","wb") as f: pickle.dump((bounds,pairs),f)
```
