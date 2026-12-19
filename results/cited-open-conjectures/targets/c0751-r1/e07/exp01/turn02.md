```python
from collections import defaultdict, Counter
from itertools import product

def shadow(k):
    return {-1:[3*i-1 for i in range(-k,k+2)],
            0:[2*i-1 for i in range(-3*k-2,3*k+4) if i!=1],
            1:[3*i+1 for i in range(-k-1,k+1)],2:[-1]}

def divmod2(f,g):
    q=0
    while f.bit_length()>=g.bit_length():
        b=1<<(f.bit_length()-g.bit_length())
        q ^= b
        f ^= g*b
    return q,f

def sf(f):
    g=((f & 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)>>1)
    h=f
    while g:
        h,g=g,divmod2(h,g)[1]
    return divmod2(f,h)[0]

def insert(B,v):
    while v>1:
        j=v.bit_length()-1
        if B[j]:
            v^=B[j]
        else:
            B[j]=v
            return True
    return not v

def pencil(k,c):
    X,Z=shadow(1),shadow(k)
    F=sorted({x+c*z for x,z in product(X[1],Z[1])})
    C=sorted({x+c*z for x,z in product(X[0],Z[0])})
    D=-1-c
    assert all(v%2==D%2 for v in C)
    n=len(F)
    cells=[[1<<F.index(x+c*z) for z in Z[1]] for x in X[1]]
    req=[sum(row) for row in cells]+[sum(col) for col in zip(*cells)]
    groups=defaultdict(list)
    for f in range(1,1<<n):
        if all(f&r for r in req):
            groups[sf(f)].append(f)
    # Twice the projection parameter b. Noninteger b with collisions
    # only matters at half-integers (D minus an L level is divisible by 3).
    # All those tests are exactly square-product, already imposed.
    lo,hi=min(C),max(C)
    T=sorted(set([-a-v for a in F for v in C]+[v-a for a in F for v in C]+
                 [-(a+b)//2 for a in F for b in F if (a+b)%2==0]+
                 [-(a+D)//3 for a in F]+[a-D for a in F]+[(v-D)//2 for v in C]),
             key=lambda t:-abs(t))
    # Integer level bitsets with uniform offset.
    off=2*max(abs(t) for t in T)+max(map(abs,F+C+[D]))+2
    cmask=sum(1<<(off+x) for x in C)
    mvars={x:(1<<(i+1)) for i,x in enumerate(C)}
    def shift(v,t):
        return v<<t if t>=0 else v>>-t
    def middle_bits(v):
        r=0
        while v:
            a=v&-v
            r|=mvars[a.bit_length()-1-off]
            v-=a
        return r
    from functools import lru_cache
    middle_bits=lru_cache(120000)(middle_bits)
    good=[]
    for group in groups.values():
        rows=[]
        for f in group:
            vals=[x for i,x in enumerate(F) if f>>i&1]
            rows.append((f,sum(1<<(off-x) for x in vals),sum(1<<(off+x) for x in vals)))
        for f,l,_ in rows:
            for g,_,r in rows:
                fixed=f.bit_count()+g.bit_count()+1
                basis=[0]*(len(C)+1)
                insert(basis,((1<<(len(C)+1))-2)|(fixed&1))
                for t in T:
                    o=shift(l,-t)|shift(r,t)|(1<<(off+D+2*t))
                    eq=middle_bits(o&cmask)|((o.bit_count()^fixed)&1)
                    if not insert(basis,eq):
                        break
                else:
                    good.append((f,g,len(C)-sum(bool(v) for v in basis)))
    print("k,c",k,c,"m",n,"square pairs",sum(len(g)**2 for g in groups.values()),
          "pencil solutions",len(good),"equal",sum(f==g for f,g,_ in good),
          "middle nullities",dict(Counter(t for _,_,t in good)),flush=True)
    print("first pairs",[(hex(f),hex(g)) for f,g,_ in good[:12]],flush=True)
    return good

for k in (1,2,3):
    for c in (1,-1):
        pencil(k,c)
```
