```python
from fractions import Fraction as F
from collections import Counter
from math import factorial, prod, lcm
from itertools import product

G = 2**15 * 3**10 * 5**3 * 7**2 * 13 * 19 * 31
H = 512 * factorial(9)//2
degree = G//H
cut = F(89,325)

def parts(n,k):
    if n == 0:
        yield ()
    for i in range(1,min(n,k)+1):
        for a in parts(n-i,i):
            yield (i,)+a

def par(x): return x.bit_count()%2
def q(x): return par((x&15)&(x>>4))
def mul(x,y): return x^y^(par((x>>4)&y&15)<<8)
def lin(L,x):
    r=0
    while x:
        b=x&-x
        r ^= L[b.bit_length()-1]
        x ^= b
    return r

V=[x for x in range(512) if not par(x)]
aa=[]; bb=[]
while len(V)>1:
    a=next(x for x in V if x and x.bit_count()%4==0)
    b=next(x for x in V if x.bit_count()%4==0 and par(x&a))
    aa.append(a); bb.append(b)
    V=[x for x in V if not par(x&a) and not par(x&b)]
def coords(x): return sum(par(x&v)<<i for i,v in enumerate(bb+aa))
def cliff(v,j):
    return sum(1<<(j^(1<<i)) for i in range(4)
               if v>>(i+4 if j&(1<<i) else i)&1)
adj=[tuple(cliff(coords(3<<i),j) for j in range(16)) for i in range(8)]
half=[0,3,5,6,15,12,10,9]

def images(a,twist):
    p=[]; s=0
    for k in a:
        p+=list(range(s+1,s+k))+[s]; s+=k
    natural=[coords(sum(((v>>i)&1)<<p[i] for i in range(9))) for v in aa+bb]
    arr=list(range(9)); word=[]
    for j,t in enumerate(p):
        k=arr.index(t)
        while k>j:
            arr[k],arr[k-1]=arr[k-1],arr[k]
            word.append(k-1); k-=1
    if twist: word=[0]+word+[0]
    spin=[]
    for j in half:
        v=1<<j
        for i in word: v=lin(adj[i],v)
        spin.append(sum((v>>k&1)<<i for i,k in enumerate(half)))
    return natural,spin

def local(cols,m):
    assert all(q(lin(cols,v))==q(v) for v in range(256))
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
    sqzero=[v for v in range(1,256) if not q(v) and au[v]&255==v]
    even=[Counter(),Counter()]
    oddfix=[F(0),F(0)]
    oddm=[0,0]
    for e in range(512):
        v=e; power=0
        for _ in range(m):
            power=mul(power,v); v=au[v]
        power=mul(power,conjugator)
        for t in (0,1):
            w=power^(t<<8)
            if w==256: even[t][2*m]+=1
            if q(w&255): even[t][4*m]+=1
            if w==0 and m%2:
                f=1+2*sum((au[u]>>8)==par((((e&15)<<4)|((e>>4)&15))&u)
                          for u in sqzero)
                # The cyclic p-group <h> acts on all Th involutions.
                # If m is a p-power, f == degree mod p.
                for p in (3,5,7):
                    k=m
                    while k%p==0: k//=p
                    if k==1 and m>1: f+=(degree-f)%p
                if m==1: f=degree
                oddfix[t]+=F(1,f)
                oddm[t]+=1
    assert oddfix[0]==oddfix[1]
    return even,oddfix[0],oddm[0]

for mode in (0,1):
    fixed=F()
    oddmass=F()
    base=Counter()
    choices=[]
    for a in parts(9,9):
        if (9-len(a))%2: continue
        mult=factorial(9)//prod(i**a.count(i)*factorial(a.count(i)) for i in set(a))
        split=all(i%2 and a.count(i)==1 for i in a)
        for twist in range(1+split):
            n=mult//(1+split)
            ev,of,om=local(images(a,twist)[mode],lcm(*a))
            fixed+=n*of/H
            oddmass+=F(n*om,H)
            options=[Counter({o:n*v for o,v in c.items()}) for c in ev]
            if options[0]==options[1]:
                base+=options[0]
            else: choices.append((a,options))
            if mode and om:
                print("odd quotient",a,twist,"H-mass",F(n*om,H),
                      "upper fixed G-mass",n*of/H)
    feasible=[]
    for bits in product(range(2),repeat=len(choices)):
        counts=base.copy()
        for bit,(_,v) in zip(bits,choices): counts+=v[bit]
        # All even-order elements are counted exactly once via their cyclic
        # involution. Hence counts[o]*degree is the number of order o.
        # Apply Frobenius divisibility for x^d=1 at pure 2-powers and
        # at d = |G|_{2'} * 2^i (the latter includes every odd element).
        odds=G-degree*sum(counts.values())
        ok=True
        for i in range(16):
            for d,oddcount in ((2**i,1),(G//2**(15-i),odds)):
                if (oddcount+degree*sum(v for o,v in counts.items() if d%o==0))%d:
                    ok=False; break
            if not ok: break
        if ok: feasible.append((F(odds,G)-fixed,bits,counts))
    print("Th mode",mode,"odd H mass",oddmass,"odd fixed G upper bound",fixed,
          "feasible",len(feasible),"of",2**len(choices))
    if feasible:
        lo,bits,counts=min(feasible,key=lambda r:r[0])
        print("certified lower bound",lo,"margin",lo-cut,"even orders",sorted(counts))
        print("alternative lower bounds",[(str(v),n) for v,n in
                                         sorted(Counter(r[0] for r in feasible).items())])
```
