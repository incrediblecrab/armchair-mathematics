```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from time import monotonic

def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)]
            + [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i!=1]
            + [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

X,Z=A(1),A(5)
S=[(x,y,z) for x,y in X for z,v in Z if y==v]

def pgcd(a,b):
    while b:
        while a and a.bit_length()>=b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        a,b=b,a
    return a

def div(a,b):
    q=0
    while a:
        d=a.bit_length()-b.bit_length()
        assert d>=0
        q |= 1<<d
        a ^= b<<d
    return q

def pencil(c):
    # Exact endpoint/mask catalogs for the two outer layers in h=x+cz.
    # Reflect the y=1 layer so both use the same height indices.
    H={y:sorted({x+c*z for x,Y,z in S if Y==y}) for y in (-1,0,1,2)}
    B,M=H[-1],H[0]
    assert H[1]==sorted(-h for h in B)
    assert B==list(range(B[0],B[-1]+1,3))
    apex,=H[2]
    grid=[(x,z) for x,y,z in S if y==-1]
    requirements=[]
    for j in (0,1):
        for v in sorted({p[j] for p in grid}):
            requirements.append(sum(1<<B.index(x+c*z) for x,z in grid
                                    if (x,z)[j]==v))
    groups=defaultdict(list)
    offset=180
    bit=lambda h: 1<<(h+offset)
    middle=sum(map(bit,M))
    pos={}; neg={}
    for mask in range(1,1<<len(B)):
        if not all(mask&r for r in requirements): continue
        ev=sum(((mask>>(2*i))&1)<<i for i in range((len(B)+1)//2))
        od=sum(((mask>>(2*i+1))&1)<<i for i in range(len(B)//2))
        g=pgcd(ev,od)
        # Odd coefficients of U*V vanish iff their reduced (even,odd)
        # pairs agree, since E_U O_V = O_U E_V over F2[X].
        groups[div(ev,g),div(od,g)].append(mask)
        pos[mask]=sum(bit(h) for i,h in enumerate(B) if mask>>i&1)
        neg[mask]=sum(bit(-h) for i,h in enumerate(B) if mask>>i&1)
    bs=set()
    for y,Y in combinations(sorted(H),2):
        for h in H[y]:
            for k in H[Y]:
                if (h-k)%(Y-y)==0: bs.add((h-k)//(Y-y))
                else:
                    # Only outer-layer pairs can collide at nonintegral b.
                    assert (y,Y)==(-1,1)
    bs=sorted(bs,key=lambda b:(-abs(b),b))
    ts=[bit(apex+2*b) for b in bs]
    unique=sum(map(len,groups.values()))
    pairs=sum(len(v)**2 for v in groups.values())
    print("c",c,"outer masks covering axes",unique,"half-integral-compatible pairs",pairs,
          "integer equations",len(bs),"middle variables",len(M),flush=True)

    def elim(rows,eq):
        while eq>1:
            i=eq.bit_length()-1
            r=rows[i]
            if not r:
                rows[i]=eq
                return True
            eq ^= r
        return not eq

    hist=Counter(); ends=Counter(); examples=[]
    for vs in groups.values():
        for u in vs:
            P=pos[u]
            left=[P>>b if b>=0 else P<<(-b) for b in bs]
            for v in vs:
                Q=neg[v]
                rows=[0]*(offset+max(M)+2)
                if not elim(rows,middle|((1+u.bit_count()+v.bit_count())&1)): continue
                for b,T,L in zip(bs,ts,left):
                    R=Q<<b if b>=0 else Q>>(-b)
                    # Compare m(1,b,c) with the generic-b count.
                    # The occupied y=0 levels meet the other three layers'
                    # union. Once the outer masks are fixed this is linear.
                    outer=L|R
                    loss=((L&R).bit_count()+bool(outer&T))&1
                    if not elim(rows,((outer|T)&middle)|loss): break
                else:
                    free=len(M)-sum(bool(r) for r in rows)
                    hist[free]+=1
                    ends[((u&-u).bit_length()-1,u.bit_length()-1,
                          (v&-v).bit_length()-1,v.bit_length()-1)]+=1
                    if len(examples)<5: examples.append((hex(u),hex(v),free))
    print("c",c,"surviving outer endpoint tuples",len(ends),"outer pairs by middle nullity",
          sorted(hist.items()),"total pencil masks",sum(n*(1<<f) for f,n in hist.items()),
          "examples",examples,"seconds",round(monotonic()-clock,2),flush=True)

clock=monotonic()
for c in (-1,1): pencil(c)
```
