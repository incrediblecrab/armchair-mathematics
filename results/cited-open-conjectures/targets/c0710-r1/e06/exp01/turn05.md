```python
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
from sympy import factorint

# Full genus-two 2-descent on the most recurrent nonsymmetric sextets
# left by the symmetric exclusions. Frequencies are mask counts, not ranks.
targets = [
 (8,(0,2,6,7,25,27)), (8,(0,4,8,20,22,27)),
 (7,(0,1,5,18,26,28)), (7,(0,1,6,8,17,27)), (7,(0,1,6,17,18,27)),
 (7,(0,1,7,14,25,27)), (7,(0,1,8,10,25,27)), (7,(0,1,8,13,17,22)),
 (7,(0,1,8,17,22,26)), (7,(0,1,9,21,22,25)), (7,(0,1,11,13,18,23)),
 (7,(0,1,12,16,21,25)), (7,(0,1,12,20,21,28)), (7,(0,2,4,21,25,27)),
 (7,(0,2,7,18,24,28)), (6,(0,1,2,7,23,27)), (6,(0,1,3,18,26,28)),
 (6,(0,1,3,19,23,26)), (6,(0,1,4,11,20,23)), (6,(0,1,4,17,22,28)),
]

def insert(B,v):
    while v:
        k = v.bit_length()-1
        if k not in B:
            B[k] = v
            return True
        v ^= B[k]
    return False

@lru_cache(maxsize=250000)
def loc(v,p):
    assert v
    if not p:
        return int(v<0)
    n = 0
    while v%p==0:
        n ^= 1
        v //= p
    if p==2:
        # bits: valuation, (-1)-unit character, 2-unit character
        return n | (((v-1)//2 % 2)<<1) | (((v*v-1)//8 % 2)<<2)
    return n | (int(pow(v%p,(p-1)//2,p)!=1)<<1)

def hil(a,b,p):
    if not p:
        return a&b
    va,vb = a&1,b&1
    if p==2:
        return (((a>>1)&(b>>1)&1) ^ (va*(b>>2)) ^ (vb*(a>>2)))
    return (va*vb*((p-1)//2) ^ va*(b>>1) ^ vb*(a>>1))&1

@lru_cache(None)
def primes(d):
    return tuple(map(int,factorint(d)))

def model(I):
    # X=K/t, Y=K²*y/t³ gives a monic quintic. Translate the smallest
    # root to 0 and divide out the largest common square in the differences.
    K = prod(I[1:])
    e = sorted(-K//i for i in I[1:])
    r = e[0]
    h = prod(int(p)**(int(v)//2) for p,v in factorint(gcd(*(x-r for x in e))).items())
    return tuple((x-r)//(h*h) for x in e), (K,r,h)

def local_witnesses(e,p):
    # For five rational Weierstrass roots the split Kummer map evaluates
    # x-e_j, replacing the zero entry at a branch by f'(e_j).
    L = 1 if not p else 3 if p==2 else 2
    goal = 2 if not p else 6 if p==2 else 4
    B,wit = {},[]
    def take(v):
        assert v[0]^v[1]^v[2]^v[3]^v[4]==0
        if insert(B,sum(v[j]<<(L*j) for j in range(4))):
            wit.append(v)
        assert len(wit)<=goal
    for r in e:
        a = [r-x for x in e]
        a[a.index(0)] = prod(v for v in a if v)
        take(tuple(loc(v,p) for v in a))
    if not p or len(B)==goal:
        return wit,goal
    levels = set(range(-3,4))
    for x,y in combinations(e,2):
        d,k = y-x,0
        while d%p==0:
            k+=1
            d//=p
        levels.update(range(max(0,k-2),k+5))
    for k in sorted(levels):
        den,step = p**max(-k,0),p**max(k,0)
        for r in e:
            for u in range(1,17 if p==2 else 2*p):
                if u%p==0: continue
                a = [den*(r-x)+u*step for x in e]
                if 0 in a: continue
                v = tuple(loc(n,p)^loc(den,p) for n in a)
                if v[0]^v[1]^v[2]^v[3]^v[4]: continue
                take(v)
                if len(B)==goal: return wit,goal
    return wit,goal

def bound(I):
    e,trans = model(I)
    S = sorted({2}.union(*(primes(y-x) for x,y in combinations(e,2))))
    G = [-1]+S
    rows,details = {},[]
    # Good odd places outside S have unramified Kummer image. The global
    # ambient space therefore has four independent S-unit squareclasses;
    # the fifth is their product. At each place the local image is isotropic
    # for the sum of the five Hilbert symbols (split 2-descent pairing).
    # Incomplete local bases give valid weaker bounds, not exclusions.
    for p in [0]+S:
        W,goal = local_witnesses(e,p)
        old = len(rows)
        for v in W:
            row = sum(hil(loc(g,p),v[j]^v[4],p)<<(j*len(G)+i)
                      for j in range(4) for i,g in enumerate(G))
            insert(rows,row)
        assert all(sum(hil(a,b,p) for a,b in zip(u,v))%2==0 for u,v in combinations(W,2))
        details.append((p,len(W),goal,len(rows)-old))
    ambient = 4*len(G)
    upper = ambient-len(rows)-4  # all of J[2] is rational
    assert upper>=0
    return upper,e,trans,ambient,details

low = []
for coverage,I in targets:
    ub,e,trans,ambient,details = bound(I)
    print("I",I,"coverage",coverage,"Jacobian rank <=",ub,
          "partial local images",[(p,n,k) for p,n,k,_ in details if n<k])
    if ub<2:
        print("  monic roots",e,"(K,shift,scale)",trans,"ambient",ambient,
              "(place,image dim,target,new constraints)",details)
        low.append(I)
print("certified rank < 2 targets for Chabauty:",low)
```
