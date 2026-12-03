```python
from fractions import Fraction as F
from collections import Counter
from itertools import combinations
from math import factorial, prod, lcm

# Compute a lower bound from C_Th(t) alone. Every even-order element
# determines a unique involution (its midpoint). Thus its ambient mass
# is the fraction of h in H=C_G(t) with midpoint t. An odd h in H
# contributes at most 1/f_H(h) to the corresponding fixed-point mass.
def parts(n,k):
    if not n:
        yield ()
    for j in range(1,min(n,k)+1):
        for p in parts(n-j,j):
            yield (j,)+p

V = [v for v in range(512) if v.bit_count()%2==0]
S = {v for v in V if v.bit_count()%4==0}
spaces={frozenset([0])}
for _ in range(4):
    larger=set()
    for W in spaces:
        for v in S-W:
            T={w^v for w in W}
            if T<=S: larger.add(W|T)
    spaces=larger
base=next(iter(spaces))
fams=[[w for w in spaces if (len(w&base).bit_length()-1)%2==i] for i in range(2)]

# Recover the two spin modules from their polar spaces. Distinct
# generators in one family are nonorthogonal iff their intersection is 0.
def spin_coords(fam):
    piv={}
    probes=[]
    for w in fam:
        r=sum(1<<j for j,u in enumerate(fam) if len(w&u)==1)
        while r and r.bit_length() in piv: r^=piv[r.bit_length()]
        if r:
            piv[r.bit_length()]=r
            probes.append(w)
    assert len(probes)==8
    return {w:sum(1<<j for j,u in enumerate(probes) if len(w&u)==1) for w in fam}
spin=[spin_coords(f) for f in fams]
singular=[{v&255 for v in S}]+[{0}|set(d.values()) for d in spin]

def extend(pairs):
    p={}
    for x,y in pairs:
        while x and x.bit_length() in p:
            a,b=p[x.bit_length()]; x^=a; y^=b
        if x: p[x.bit_length()]=(x,y)
        else: assert not y
    assert len(p)==8
    def at(x):
        y=0
        while x:
            a,b=p[x.bit_length()]; x^=a; y^=b
        return y
    return [at(x) for x in range(256)]

class Extra:
    def __init__(self,s):
        Q=lambda v:int(v not in s)
        rows=[(Q(1<<i)<<i) | sum((Q((1<<i)^(1<<j))^Q(1<<i)^Q(1<<j))<<j
                                   for j in range(i)) for i in range(8)]
        r=[0]*256
        for v in range(1,256): r[v]=r[v&(v-1)]^rows[(v&-v).bit_length()-1]
        self.r=r
        assert all(((r[v]&v).bit_count()%2)==Q(v) for v in range(256))
    def mul(self,x,y):
        return x^y^((((self.r[x&255]&y&255).bit_count()&1))<<8)
    def bound(self,A,k):
        mul=self.mul
        # Lift the isometry to an automorphism alpha of E by its
        # images on the eight standard generators.
        aut=[0]*512
        for i in range(8):
            b=1<<i
            for v in range(b):
                aut[mul(v,b)]=mul(aut[v],A[b])
        for v in range(256): aut[v+256]=aut[v]^256
        assert all((aut[v]&255)==A[v] for v in range(256))
        seq=list(range(512)); norm=[0]*512
        for _ in range(k):
            norm=[mul(x,y) for x,y in zip(norm,seq)]
            seq=[aut[y] for y in seq]
        lifts=[u for u in range(512) if aut[u]==u and
               all(mul(u,1<<i)==mul(seq[1<<i],u) for i in range(8))]
        assert len(lifts)==2
        scores=[]
        for u in lifts:
            score=F(0)
            for x,N in enumerate(norm):
                w=mul(N,u)  # (x*g)^k
                if w not in (0,256):
                    score+=int(mul(w,w)==0) # midpoint a noncentral involution
                elif w==0 and k%2==0:
                    score+=1  # midpoint projects nontrivially to A9
                elif w==0:
                    fixed=sum(1 for v in range(1,512)
                              if mul(v,v)==0 and mul(v,x)==mul(x,aut[v]))
                    assert fixed>=1
                    score+=1-F(1,fixed)
            scores.append(score/512)
        return min(scores)

ext=[Extra(s) for s in singular]
tot=[F(0)]*3
for p in parts(9,9):
    if (9-len(p))%2: continue
    perm=[]; a=0
    for j in p:
        perm.extend(a+(b+1)%j for b in range(j)); a+=j
    image={v:sum(1<<perm[j] for j in range(9) if v>>j&1) for v in V}
    maps=[extend((v&255,image[v]&255) for v in V)]
    for d in spin:
        maps.append(extend((coord,d[frozenset(image[v] for v in w)]) for w,coord in d.items()))
    b=[e.bound(A,lcm(*p)) for e,A in zip(ext,maps)]
    weight=F(2,prod(j**a*factorial(a) for j,a in Counter(p).items()))
    # Split A9 classes have equal weights and an odd permutation swaps
    # the spin modules (interchanges the two families).
    if all(j%2 for j in p) and len(set(p))==len(p):
        b[1]=b[2]=(b[1]+b[2])/2
    tot=[t+weight*z for t,z in zip(tot,b)]
    print(p,b)
print("Th bounds, all embeddings:",tot)
print("worst excess:",min(tot)-F(89,325))
```
