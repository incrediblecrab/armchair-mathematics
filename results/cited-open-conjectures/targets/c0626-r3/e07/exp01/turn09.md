```python
from itertools import product, permutations, combinations
from collections import Counter
import numpy as np

seeds=[
    (8,2,2,0,2,0,0,2,2,0,0,2,0,2,2,0),
    (4,4,4,0,4,0,0,0,4,0,0,0,0,0,0,4)]
pc=np.array([i.bit_count() for i in range(1<<18)],dtype=np.uint8)

def rank(xs):
    b={}
    for x in xs:
        while x and x.bit_length() in b: x^=b[x.bit_length()]
        if x: b[x.bit_length()]=x
    return len(b)

for typ,c in enumerate(seeds):
    T=[x for x,v in enumerate(c) if v]
    if typ==0:
        odd=T[1:]
        # Affine group on the eight odd types, extended linearly fixing 0.
        assert rank(odd)==4
        basis=[]
        for x in odd:
            if rank(basis+[x])>len(basis): basis.append(x)
        coeff={int(np.bitwise_xor.reduce([0]+[v for j,v in enumerate(basis) if a>>j&1])):a
               for a in range(16)}
        perms=[]
        for image in permutations(odd,4):
            if rank(image)!=4: continue
            phi=[int(np.bitwise_xor.reduce([0]+[v for j,v in enumerate(image)
                                                  if coeff[x]>>j&1])) for x in T]
            if set(phi)==set(T): perms.append([T.index(y) for y in phi])
    else:
        cols=[16+x for x in T]
        assert rank(cols)==5 and int(np.bitwise_xor.reduce(cols))==0
        perms=list(permutations(range(6)))
    assignments={p for p in product(*(range(c[x]//2+1) for x in T)) if sum(p)==6}
    counts=Counter()
    for p in sorted(assignments):
        if p not in assignments: continue
        orb={tuple(p[i] for i in pi) for pi in perms}
        assert orb<=assignments
        assignments-=orb
        X=[x for x,t in zip(T,p) for _ in range(t)]
        X += [x for x,t in zip(T,p) for _ in range(c[x]-2*t)]
        assert len(X)==18
        rows=[(1<<18)-1]+[sum(((x>>j)&1)<<i for i,x in enumerate(X)) for j in range(4)]
        V=[0]
        for r in rows: V += [s^r for s in V]
        info=[]
        for i,x in enumerate(X):
            if rank([16+X[j] for j in info]+[16+x])>len(info): info.append(i)
        assert len(info)==5
        R=[0]
        for j in range(18):
            if j not in info: R += [v^(1<<j) for v in R]
        ids=np.arange(len(R),dtype=np.int32)
        r=np.array(R,dtype=np.int32)
        good=pc[r>>6]%2==0
        for v in V:
            y=r^v
            good &= (2*pc[y&63]+pc[y>>6])%8!=4
        assert good[0]
        g=ids[good & (ids!=0)]
        # In a 2-flat {0,a,b,a^b} use the two smallest nonzero words.
        # A 3-flat is generated uniquely by appending the least word of
        # its other coset, larger than all three words of that 2-flat.
        two=three=0
        sample=None
        for a in g:
            for b in g[(a<g)&(g<(a^g))&good[a^g]]:
                ab=a^b
                two+=1
                tail=g[(g>ab)&(g<(g^a))&(g<(g^b))&(g<(g^ab))
                       &good[g^a]&good[g^b]&good[g^ab]]
                three+=len(tail)
                if len(tail) and sample is None:
                    sample=tuple(hex(R[i]) for i in (a,b,tail[0]))
        counts[three]+=len(orb)
        print("type",typ+1,"pairs",p,"orbit",len(orb),"quotient flats by dimension",
              (len(g),two,three),"first extension",sample,flush=True)
    print("type",typ+1,"pair placements by number of dimension-8 extensions",dict(counts),flush=True)
```
