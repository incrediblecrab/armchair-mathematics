```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import math
from pysat.solvers import Solver
from pysat.formula import IDPool

covers = [
    [58888,65660,2752,5440,8199,8608,18704,37008,79872,137,266,530,1041,2081,
     3074,4130,4609,16449,16514,20484,32834,33025,34820,66304,66688,65537,65538,81920,98304],
    [47248,50976,65660,32775,137,273,386,530,704,1090,1156,2058,2368,2561,4130,
     4356,5121,8225,8708,9224,16449,18436,20488,24578,68608,70144,73984,82048,65537,65538,98304]
]
def flats(n,partial):
    F=set(e for e in partial if e.bit_count()>=2)
    for i,j in combinations(range(n),2):
        s=(1<<i)|(1<<j)
        ct=sum(e&s==s for e in F)
        assert ct<=1
        if not ct:F.add(s)
    return sorted(F,key=lambda m:(-m.bit_count(),m))

def stats_mel(n,F):
    import numpy as np
    S=np.arange(1<<n,dtype=np.int32)
    pc=np.array([i.bit_count() for i in S.tolist()],dtype=np.int16)
    z=np.zeros(len(S),dtype=np.int16)
    valid=pc>=3
    for e in F:
        m=pc[S&e]
        z+=np.where(m>=2,3-m,0)
        valid&=(m!=pc)
    bad=np.flatnonzero(valid & (z<3))
    return len(bad), (min(((int(pc[s]),int(s),int(z[s])) for s in bad),default=None))

def chiro(n,F,cap=1,check_bases=False):
    triples=list(combinations(range(n),3))
    T={}
    nz=[]
    for i,j,k in triples:
        m=(1<<i)|(1<<j)|(1<<k)
        if any(e&m==m for e in F):continue
        nz.append((i,j,k))
        x=len(nz)
        for t in ((i,j,k),(j,k,i),(k,i,j)):T[t]=x
        for t in ((i,k,j),(j,i,k),(k,j,i)):T[t]=-x
    def det(i,j,k):return T.get((i,j,k),0)
    piv={}
    def add(row):
        while row>1:
            i=row.bit_length()-1
            if i not in piv:piv[i]=row;return True
            row^=piv[i]
        return not row
    def signrow(*terms):
        return sum(1 for t in terms if t<0)%2 ^ xorbits(terms)
    def xorbits(terms):
        m=0
        for t in terms:m^=1<<abs(t)
        return m
    # Gauge fix only independent point reorientations.
    gauge={}
    for t in nz:
        mask=sum(1<<i for i in t)
        while mask:
            i=mask.bit_length()-1
            if i not in gauge:
                gauge[i]=mask;assert add(1<<det(*t));break
            mask^=gauge[i]
    for e in F:
        I=[u for u in range(n) if e>>u&1]
        if len(I)<3:continue
        O=[u for u in range(n) if not e>>u&1]
        h=O[0];i,j=I[:2]
        for a,b in combinations(I,2):
            for x in O[1:]:
                if not add(signrow(det(i,j,h),det(a,b,h),det(i,j,x),det(a,b,x))):
                    return "parity UNSAT",0,[],[]
    expr=[0]*(len(nz)+1);d=0
    for i in range(1,len(expr)):
        if i not in piv:
            d+=1;expr[i]=1<<d
        else:
            row=piv[i]^(1<<i);v=row&1;row^=v
            while row:
                b=row&-row;row-=b;v^=expr[b.bit_length()-1]
            expr[i]=v
    def sg(t):return expr[abs(t)]^(t<0)
    # GP: for each common pivot and four other elements, the three
    # nonzero signed products must either be absent or contain both signs.
    clauses=set()
    for I in combinations(range(n),5):
        for h in I:
            a,b,c,f=[i for i in I if i!=h]
            args=[]
            for x,y,z in [(det(h,a,b),det(h,c,f),0),
                          (det(h,a,c),det(h,b,f),1),
                          (det(h,a,f),det(h,b,c),0)]:
                if x and y:args.append(sg(x)^sg(y)^z)
            if not args:continue
            base=args[0]
            diffs={x^base for x in args[1:]}-{0}
            if 1 in diffs:continue
            if not diffs:return "GP constant contradiction",d,[],[]
            clauses.add(tuple(sorted(diffs)))
    pool=IDPool()
    free=[pool.id() for _ in range(d)]
    cnf=[]
    @lru_cache(None)
    def linear(m):
        if m&1:return -linear(m^1)
        b=m&-m;i=b.bit_length()-2
        if m==b:return free[i]
        x=free[i];y=linear(m^b);q=pool.id()
        cnf.extend(([x,y,-q],[-x,-y,-q],[x,-y,q],[-x,y,q]))
        return q
    for c in sorted(clauses):cnf.append([linear(m) for m in c])
    found=[];results=[]
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        while len(found)<cap and sol.solve():
            pos={x for x in sol.get_model() if x>0}
            u=sum(1<<(i+1) for i,x in enumerate(free) if x in pos)|1
            found.append(u)
            if check_bases:
                def s(t):return (sg(t)&u).bit_count()%2
                topes=set()
                for e in F:
                    I=[i for i in range(n) if e>>i&1]
                    O=[i for i in range(n) if not e>>i&1]
                    i,j=I[:2];h=O[0]
                    cout=sum(s(det(i,j,k))<<k for k in O)
                    om=((1<<n)-1)^e
                    for i in I:
                        mid=e^(1<<i)
                        cmid=sum(s(det(h,i,k))<<k for k in I if k!=i)
                        for x,y,z in product(range(2),repeat=3):
                            topes.add((cout^(om*x))|(cmid^(mid*y))|(z<<i))
                target=[sum(i+j+k==r for i in range(2) for j in range(8) for k in range(10))
                        for r in range(18)]
                assert len(topes)==sum(target)
                simp=match=0;good=[];fail=[]
                for base in sorted(topes):
                    M=sorted((t^base for t in topes),key=lambda q:(q.bit_count(),q))
                    H=Counter(q.bit_count() for q in M)
                    if H[1]!=3:continue
                    simp+=1
                    if any(H[i]!=v for i,v in enumerate(target)):continue
                    match+=1
                    upper=[sum(1<<j for j,y in enumerate(M) if x&~y==0) for x in M]
                    witness=None
                    for i,j in combinations(range(len(M)),2):
                        U=upper[i]&upper[j];k=(U&-U).bit_length()-1
                        if U&~upper[k]:
                            V=U&~upper[k];l=(V&-V).bit_length()-1
                            witness=(M[i],M[j],M[k],M[l]);break
                    if witness:fail.append((base,witness))
                    else:good.append(base)
                results.append((len(topes),simp,match,len(good),good[:1],fail[:1]))
            sol.add_clause([-x if x in pos else x for x in free])
        exhausted=not sol.solve()
    return ("complete" if exhausted else "capped"),d,found,results

# Check the normalization and GP encoding against a real simple collinearity.
pts=[(0,0),(1,0),(2,0),(0,1),(1,2),(2,1)]
cf=flats(len(pts),{sum(1<<k for k,(x,y) in enumerate(pts)
                        if (x-X)*(v-Y)==(y-Y)*(u-X))
                   for (X,Y),(u,v) in combinations(pts,2)})
assert chiro(len(pts),cf)[2]

for h,L in enumerate(covers):
    F=flats(17,L)
    mel=stats_mel(17,F)
    print("orbit",h,"flat multiplicities",dict(sorted(Counter(e.bit_count() for e in F).items())),
          "Melchior violations and smallest witness (size, mask, surplus)",mel,flush=True)
    st,d,sol,res=chiro(17,F,200,True)
    print("chirotope status",st,"free sign bits after gauge and line parity",d,
          "normalized completions",len(sol),"tope/base outcomes",Counter(str(r) for r in res),flush=True)
    if not sol:
        subset=list(range(17))
        for i in reversed(range(17)):
            trial=[x for x in subset if x!=i]
            ff=flats(len(trial),[sum(((e>>j)&1)<<k for k,j in enumerate(trial)) for e in F])
            if max(e.bit_count() for e in ff)==len(trial):continue
            if not chiro(len(trial),ff)[2]:subset=trial
        ff=flats(len(subset),[sum(((e>>j)&1)<<k for k,j in enumerate(subset)) for e in F])
        print("nonorientable restriction, original indices",subset,
              "its rich lines in local bits",[e for e in ff if e.bit_count()>=3],
              "status and dimension",chiro(len(subset),ff)[:2],flush=True)
```
