```python
from fractions import Fraction as F
from math import factorial, prod, lcm

cut = F(89, 325)
# In Ly, |H|=|2.A11|. A Sylow 11-subgroup has order 11 and
# centralizes a 3-element (use the subgroup 3.McL). In H an
# 11-element has centralizer 22, so that 3-element moves z in
# an orbit of length 3 among the involutions commuting with it.
ly = 1-F(131,256)-F(63,256)+F(2,3)*F(1,11)
print("Ly lower bound and margin:", ly, ly-cut)

# Th: work locally in H=C_Th(z)=2_+^(1+8).A9, E=O_2(H).
# If f(h) counts G-involutions centralizing h, fixed-pair counting gives
# delta = Pr_H(h even, its cyclic involution != z)
#       + E_H[1_{h odd} (1-1/f(h))].
# Use only the involutions in E for a lower bound on f(h).
# Test both the deleted and half-spin A9 embeddings in O8+(2);
# the other half-spin is obtained by an outer automorphism of A9.

def parts(n, k):
    if not n:
        yield ()
    for i in range(1,min(n,k)+1):
        for a in parts(n-i,i):
            yield (i,)+a

def par(x): return x.bit_count()%2
def swap(x): return ((x&15)<<4)|(x>>4)
def quad(x): return par((x&15)&(x>>4))
def mul(x,y):
    return x^y^(par((x>>4)&y&15)<<8)

def linear(cols,x):
    r=0
    while x:
        b=x&-x
        r ^= cols[b.bit_length()-1]
        x ^= b
    return r

# A hyperbolic basis for the even subsets of nine points, with
# quadratic form wt/2 mod 2. Coordinate bits 0..3,4..7 are dual.
space=[i for i in range(512) if not par(i)]
aa=[]; bb=[]
while len(space)>1:
    a=next(x for x in space if x and x.bit_count()%4==0)
    b=next(x for x in space if x.bit_count()%4==0 and par(a&x))
    aa.append(a); bb.append(b)
    space=[x for x in space if not par(a&x) and not par(b&x)]
basis=aa+bb
def coords(x):
    return sum(par(x&v)<<i for i,v in enumerate(bb+aa))

def clif(v,j):
    # Clifford multiplication on one exterior-algebra basis monomial j.
    r=0
    for i in range(4):
        b=1<<i
        if ((v>>(i+4 if j&b else i))&1):
            r ^= 1<<(j^b)
    return r
adj=[tuple(clif(coords(3<<i),j) for j in range(16)) for i in range(8)]
half=[0,3,5,6,15,12,10,9]

def images(a):
    p=[]; s=0
    for k in a:
        p+=list(range(s+1,s+k))+[s]; s+=k
    natural=[coords(sum(((v>>i)&1)<<p[i] for i in range(9))) for v in basis]
    arr=list(range(9)); word=[]
    for j,t in enumerate(p):
        k=arr.index(t)
        while k>j:
            arr[k],arr[k-1]=arr[k-1],arr[k]
            word.append(k-1); k-=1
    spin=[]
    for j in half:
        v=1<<j
        for i in word: v=linear(adj[i],v)
        assert not any(v>>k&1 for k in range(16) if par(k))
        spin.append(sum((v>>k&1)<<i for i,k in enumerate(half)))
    return natural,spin

def local(cols,m):
    assert all(quad(linear(cols,v))==quad(v) for v in range(256))
    # Automorphism alpha of E over the specified isometry: send
    # each standard generator to the indicated lift with sign zero.
    au=[0]*512
    for v in range(1,256):
        b=1<<(v.bit_length()-1)
        au[v]=mul(au[v^b],cols[b.bit_length()-1])
    for v in range(256): au[256+v]=au[v]^256
    conjugator=0
    for j in range(8):
        v=1<<j
        for _ in range(m): v=au[v]
        assert v&255==1<<j
        conjugator |= (v>>8)<<(j^4)
    assert au[conjugator]==conjugator
    sqzero=[v for v in range(1,256) if not quad(v) and au[v]&255==v]
    bounds=[F(0),F(0)]
    for e in range(512):
        v=e; power=0
        for _ in range(m):
            power=mul(power,v); v=au[v]
        power=mul(power,conjugator)
        for t in (0,1):
            w=power^(t<<8)   # (e h0)^m, allowing either lift of alpha^m
            if (w&255 and not quad(w&255)) or (w==0 and m%2==0):
                bounds[t]+=1
            elif w==0 and m%2:
                f=1+2*sum((au[u]>>8)==par(swap(e&255)&u) for u in sqzero)
                bounds[t]+=1-F(1,f)
    return min(bounds)/512

tot=[F(0),F(0)]
for a in parts(9,9):
    if (9-len(a))%2: continue
    wt=F(2,prod(i**a.count(i)*factorial(a.count(i)) for i in set(a)))
    m=lcm(*a)
    cs=images(a)
    for k,cols in enumerate(cs):
        b=local(cols,m)
        # For split S9 classes also include the odd-conjugate class.
        if k==1 and all(i%2 and a.count(i)==1 for i in a):
            A=adj[0]
            other=[]
            for j in half:
                v=A[j]
                p=[]; s=0
                for n in a: p+=list(range(s+1,s+n))+[s]; s+=n
                arr=list(range(9))
                for j0,t0 in enumerate(p):
                    h=arr.index(t0)
                    while h>j0:
                        arr[h],arr[h-1]=arr[h-1],arr[h]
                        v=linear(adj[h-1],v); h-=1
                v=linear(A,v)
                other.append(sum((v>>h&1)<<i for i,h in enumerate(half)))
            b=(b+local(other,m))/2
        tot[k]+=wt*b
print("Th local lower bounds (deleted, spin):",tot)
print("Margins:",[t-cut for t in tot])
```
