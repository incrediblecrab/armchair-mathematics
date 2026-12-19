```python
from itertools import product
from functools import lru_cache
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# In a failing rooted family, how many members must lie OUTSIDE each
# middle rank? Do not assume a uniform dense fiber. A four-set shattered
# even by a mixed-rank subfamily confined to the lower (upper) half is
# anchored. More generally check the full and empty witness cells in
# each rank/tag container before deciding which kind of credit to use.
def bits(X): return sum(1 << x for x in X)
def elems(B):
    while B:
        b=B&-B; B-=b
        yield b.bit_length()-1
M=[bits(x for x in range(512) if x>>i&1) for i in range(9)]
def shift(B,i):
    a=1<<i
    moving=B&M[i]&~(B<<a)
    return (B^moving)|(moving>>a)

def study(k,j,Ns):
    root=(1<<k)-1; forbidden=(1<<j)-1
    bs=[b for b in (forbidden,root^forbidden,511^root) if b]
    typ=lambda x:tuple((x&b).bit_count() for b in bs)
    gs={}
    for x in range(512):gs.setdefault(typ(x),[]).append(x)
    groups=list(gs.values()); n=len(groups); ix={x:i for i,g in enumerate(groups) for x in g}
    gm=[bits(g) for g in groups]; reps=[g[0] for g in groups]
    V=bits(x for x in range(512) if x&root!=forbidden)
    valid=[i for i,g in enumerate(gm) if g&V]
    ub=np.ones(3*n,dtype=np.int64); lb=np.zeros_like(ub)
    for i,g in enumerate(groups):
        x=g[0]; a=x.bit_count()
        ub[i]=len(g) if i in valid else 0
        ub[n+i]=int(x&root!=root)
        if a<k or (k==2 and a==2 and x!=root):lb[n+i]=1
        ub[2*n+i]=int(a==4 and bool(V&((1<<x)|(1<<(511^x)))))
    rows={}
    def add(d,b):
        key=tuple(sorted((i,int(x)) for i,x in d.items() if x))
        rows[key]=min(b,rows.get(key,b))
    for i,x in enumerate(reps):
        for v in range(9):
            if x>>v&1:add({n+i:1,n+ix[x^(1<<v)]:-1},0)
        if x.bit_count()!=4:continue
        add({2*n+i:1,n+i:-1},0)
        # An unanchored shattered probe has both a STRICT full witness
        # and a STRICT empty witness. Count incidences in each orbit.
        for full in (True,False):
            d={n+i:len(groups[i]),2*n+i:-len(groups[i])}
            for p in valid:
                y=reps[p]
                cnt=sum((s&y==s and s!=y) if full else (s&y==0 and (511^s)!=y)
                        for s in groups[i])
                if cnt:d[p]=-cnt
            add(d,0)
    # Exact LYM along every chain of the block-count grid.
    from math import lcm
    D=lcm(*(len(g) for g in groups))
    def chain(x,rem,d):
        d=d|{ix[x]:D//len(groups[ix[x]])}
        if not any(rem):add(d,D);return
        for p,b in enumerate(rem):
            if b:
                v=b&-b; m=list(rem);m[p]^=v
                chain(x|v,tuple(m),d)
    chain(0,tuple(bs),{})
    ranks=[reps[i].bit_count() for i in range(n)]
    supports=set()
    def support(I):
        I=tuple(sorted(I))
        if I:supports.add(I)
    for a in range(10):
        for b in range(a,10):
            support(i for i in valid if a<=ranks[i]<=b)
    tagclasses=sorted({typ(x&root) for x in elems(V)})
    for T in tagclasses:
        for a,b in [(0,9),(0,4),(5,9),(3,4),(4,5),(5,6),(3,3),(4,4),(5,5),(6,6)]:
            support(i for i in valid if typ(reps[i]&root)==T and a<=ranks[i]<=b)
    if k==2:
        for z in product((-1,3,4,5,6),repeat=len(tagclasses)):
            support(i for i in valid if ranks[i]==z[tagclasses.index(typ(reps[i]&root))])
    witnesses={i:[bits(x for x in range(512) if x&s==u and x not in (s,511^s))
                  for u in (0,s)] for i,s in enumerate(reps) if ranks[i]==4}
    def hist(C):
        @lru_cache(None)
        def walk(B,rem):
            if not any(rem):return frozenset([tuple((g&B).bit_count() for g in gm)])
            Z=set()
            for p,b in enumerate(rem):
                if b:
                    v=b&-b; m=list(rem);m[p]^=v
                    Z.update(walk(shift(B,v.bit_length()-1),tuple(m)))
            return frozenset(Z)
        result=walk(C,tuple(bs)); walk.cache_clear()
        return result
    for I in supports:
        C=sum(gm[i] for i in I)
        anchored={i for i,ws in witnesses.items() if any(not C&w for w in ws)}
        for H in hist(C):
            d={i:1 for i in I}
            d.update({(2*n if i in anchored else n)+i:-x for i,x in enumerate(H) if x})
            add(d,0)
    shscore={n+i:len(groups[i])*{2:63,3:48,4:14}[r]
             for i,r in enumerate(ranks) if 2<=r<=4}
    shscore.update({2*n+i:14*len(groups[i]) for i,r in enumerate(ranks) if r==4})
    base=list(rows)
    def mat(R):
        I=[];J=[];Z=[]
        for i,row in enumerate(R):
            for v,w in row:I.append(i);J.append(v);Z.append(w)
        return coo_matrix((np.array(Z,dtype=np.int64),(I,J)),shape=(len(R),3*n)).tocsr()
    A=mat(base+[tuple(shscore.items())]); b=np.array([rows[z] for z in base]+[0],dtype=np.int64)
    E=mat([tuple((i,1) for i in valid)])
    print("minimum missing size, witness size, supports, inequalities",k,j,len(supports),A.shape[0],flush=True)
    for N in Ns:
        b[-1]=84*N-757   # a strict failure has integral scaled margin <=-1
        result=[]
        for r in (4,5):
            c=np.zeros(3*n,dtype=np.int64)
            for i in valid:
                if ranks[i]!=r:c[i]=1
            g=np.array([N],dtype=np.int64)
            z=linprog(c,A_ub=A,b_ub=b,A_eq=E,b_eq=g,bounds=list(zip(lb,ub)),method="highs")
            if not z.success:
                result.append("solver-infeasible, not certified");continue
            scale=1000000
            y=np.minimum(0,np.rint(z.ineqlin.marginals*scale)).astype(np.int64)
            w=np.rint(z.eqlin.marginals*scale).astype(np.int64)
            red=c*scale-A.T@y-E.T@w
            lower=int(b@y+g@w+np.maximum(red,0)@lb+np.minimum(red,0)@ub)
            result.append(-((-lower)//scale))
        print(" N / certified minimum outside rank 4,5 for failure",N,result,flush=True)
study(2,0,range(86,95))
study(3,0,(86,90,96,102,108))
study(4,0,(86,90,96,102,108))
```
