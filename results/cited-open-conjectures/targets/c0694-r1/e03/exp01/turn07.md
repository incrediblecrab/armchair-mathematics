```python
from collections import Counter
from itertools import combinations, product
from math import factorial, prod
import numpy as np

# A constructive full-system mod-p test: use only even orbit columns of
# size prime to p. Such a column is zero mod p on every p-divisible row.
# Its prime-to-p rows and coefficients can be found inside C_S16(P),
# where P is a Sylow p-subgroup of the pin centralizer H.
I = tuple(range(16))
T = tuple(combinations(range(16), 2))

def rotation(cyc, h=1):
    g = list(I)
    for i,a in enumerate(cyc):
        g[a] = cyc[(i+h)%len(cyc)]
    return tuple(g)

def run(cycles,p):
    k = sum(map(len,cycles))
    c = list(I)
    for cyc in cycles:
        for i in cyc:
            c[i] = rotation(cyc)[i]
    c = tuple(c)
    gens = []
    for cyc in cycles:
        q = len(cyc)
        while q%p == 0:
            q //= p
        if q<len(cyc):
            gens.append(rotation(cyc,q))
    # Iterated wreath Sylow generators on each p-power exterior block.
    def block(a,m):
        if m==1:
            return
        s=m//p
        g=list(I)
        for i in range(m):
            g[a+i]=a+(i+s)%m
        gens.append(tuple(g))
        for j in range(p):
            block(a+j*s,s)
    a=k
    while a<16:
        m=1
        while m*p<=16-a:
            m*=p
        block(a,m)
        a+=m

    rots=[]
    for h in product(*(range(len(cyc)) for cyc in cycles)):
        r=list(range(k))
        for cyc,s in zip(cycles,h):
            for i,b in enumerate(cyc):
                r[b]=cyc[(i+s)%len(cyc)]
        rots.append((r,sorted(range(k),key=r.__getitem__)))
    memo={}
    def key(g):
        used=(1<<k)-1
        raw=[]
        for i in range(k):
            j=g[i]; d=0
            while j>=k:
                used |= 1<<j
                d+=1; j=g[j]
            raw.append(16*j+d)
        raw=bytes(raw)
        if raw not in memo:
            v={bytes(16*r[raw[i]>>4]+(raw[i]&15) for i in inv)
               for r,inv in rots}
            memo[raw]=(min(v),len(v))
        v,h=memo[raw]
        rest=65535^used
        tail=[]
        while rest:
            i=(rest&-rest).bit_length()-1
            j=i; d=0
            while True:
                rest^=1<<j
                d+=1; j=g[j]
                if j==i:
                    break
            tail.append(d)
        return v+bytes(sorted(tail))
    def size(v):
        return memo[v[:k]][1]*factorial(16-k)//prod(
            a**m*factorial(m) for a,m in Counter(v[k:]).items())

    # Enumerate P-equivariant bijections using the possible images of one
    # base point per P-orbit, without enumerating P or S16.
    unused=set(I)
    orbits=[]
    while unused:
        i=min(unused)
        orb=[i]; unused.remove(i)
        for j in orb:
            for t in gens:
                if t[j] in unused:
                    unused.remove(t[j]); orb.append(t[j])
        orbits.append(orb)
    choices=[]
    for orb in orbits:
        maps=[]
        for target in orbits:
            if len(orb)!=len(target):
                continue
            for b in target:
                im={orb[0]:b}
                good=True
                for j in orb:
                    for t in gens:
                        v,w=t[j],t[im[j]]
                        if v in im and im[v]!=w:
                            good=False; break
                        im[v]=w
                    if not good:
                        break
                if good and len(set(im.values()))==len(orb):
                    maps.append((sum(1<<j for j in target),tuple(im[j] for j in orb)))
        choices.append(maps)
    count=Counter()
    reps=[{},{}]
    g=list(I)
    def visit(i,used):
        if i==len(orbits):
            v=key(g)
            if v not in count:
                parity=sum(x>y for q,x in enumerate(g) for y in g[q+1:])%2
                reps[parity][v]=tuple(g)
            count[v]+=1
            return
        for mask,im in choices[i]:
            if mask&used:
                continue
            for j,b in zip(orbits[i],im):
                g[j]=b
            visit(i+1,used|mask)
    visit(0,0)
    assert all(size(v)%p == w%p != 0 for v,w in count)
    fixedT=[(i,j) for i,j in T if
            all({t[i],t[j]}=={i,j} for t in gens)]
    assert len(fixedT)%p==120%p
    rows=sorted(reps[1])
    ix={v:i for i,v in enumerate(rows)}
    rhs=np.array([size(v)%p for v in rows],dtype=np.int16)
    cols=[]
    pins={key(I),key(c)}
    for v,g in reps[0].items():
        if v not in pins and min(sum(a!=b for a,b in zip(g,h)) for h in (I,c))<5:
            continue
        a=np.zeros(len(rows),dtype=np.int16)
        arr=list(g)
        for i,j in fixedT:
            arr[i],arr[j]=arr[j],arr[i]
            a[ix[key(arr)]]+=1
            arr[i],arr[j]=arr[j],arr[i]
        if v in pins:
            rhs=(rhs-a)%p
        else:
            cols.append(a%p)
    A=np.array(cols,dtype=np.int16).reshape((len(cols),len(rows))).T
    B=np.column_stack((A,rhs))
    # Exact finite-field elimination with back-substitution and verification.
    h=0; piv=[]
    for j in range(A.shape[1]):
        hits=np.flatnonzero(B[h:,j])
        if not len(hits):
            continue
        i=h+int(hits[0])
        B[[h,i]]=B[[i,h]]
        B[h,j:]=(B[h,j:]*pow(int(B[h,j]),-1,p))%p
        ids=h+1+np.flatnonzero(B[h+1:,j])
        B[ids,j:]=(B[ids,j:]-B[ids,j,None]*B[h,j:])%p
        piv.append(j); h+=1
        if h==len(rows):
            break
    ok=not np.any(B[h:,-1])
    print("branch",k,"p",p,"|C(P)|",sum(count.values()),"|T^P|",len(fixedT),
          "prime-to-p subsystem (odd rows,free even columns,rank)",
          (len(rows),len(cols),h),flush=True)
    if ok:
        x=np.zeros(len(cols),dtype=np.int64)
        for i in reversed(range(h)):
            j=piv[i]
            x[j]=(int(B[i,-1])-B[i,:-1]@x)%p
        assert np.array_equal((A@x)%p,rhs%p)
        print(" FULL pinned orbit system feasible mod",p,
              "free nonzero counts in lifted witness",np.count_nonzero(x),flush=True)
    else:
        print(" No solution supported on prime-to-p columns; full system undecided.",flush=True)

for cycles in [((0,1,2,3,4),),((0,1,2,3),(4,5))]:
    for p in (2,3,5):
        run(cycles,p)
```
