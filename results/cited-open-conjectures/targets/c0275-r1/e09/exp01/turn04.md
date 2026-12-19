```python
from itertools import combinations
from collections import Counter, defaultdict
import numpy as np
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

def mask(a): return sum(1 << i for i in a)
def parity(a): return (-1)**sum(x > y for i,x in enumerate(a) for y in a[i+1:])
def val(c,a): return parity(a)*c[tuple(sorted(a))] if len(a)==len(set(a)) else 0
def dual(c,n):
    r=len(next(iter(c)))
    def d(a):
        b=tuple(i for i in range(n) if i not in a)
        return parity(a+b)*c[b]
    return {a:d(a) for a in combinations(range(n),n-r)}
def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
def meet(a,b,c,d):
    v=cross(cross(a,b),cross(c,d))
    return tuple(x*(1 if v[2]>0 else -1) for x in v)

A,B,C,D,E,F=[(x,y,1) for x,y in [(0,0),(1,0),(3,0),(0,1),(2,1),(7,1)]]
pts=(A,B,C,D,E,F,meet(A,E,B,D),meet(A,F,C,D),meet(B,F,C,E))
c={}
for i,j,k in combinations(range(9),3):
    v=sum(x*y for x,y in zip(cross(pts[i],pts[j]),pts[k]))
    c[i,j,k]=(v>0)-(v<0)
assert c[6,7,8]==0
c[6,7,8]=1
labels=(0,1,2,3,4,5,7,8)
nc={}
for a in combinations(range(11),4):
    u=tuple(labels[i] for i in a if i<8)
    nc[a]=val(c,u) if len(u)==3 else val(c,u+(6,)) if len(u)==2 else 0
dc=dual(nc,11)
ext=dict(dc)
for a in combinations(range(11),6):
    ext[a+(11,)]=next((v for i in range(11) if (v:=val(dc,a+(i,)))),0)
mc=dual(ext,12)
I,g=2047,2048

def faces(c,n):
    U=(1<<n)-1
    r=len(next(iter(c)))
    coc=set()
    for a in combinations(range(n),r-1):
        v=[val(c,a+(i,)) for i in range(n)]
        p=mask(i for i,x in enumerate(v) if x>0)
        m=mask(i for i,x in enumerate(v) if x<0)
        if p|m: coc.update(((p,m),(m,p)))
    out=defaultdict(set)
    for t in range(U+1):
        supports=[p|m for p,m in coc if not(p&~t or m&t)]
        union=0
        for w in supports: union|=w
        if union!=U: continue
        us={0}
        for w in supports: us.update([w|a for a in us])
        for w in us: out[U^w].add(t&w)
    return out
nf,mf=faces(nc,11),faces(mc,12)
flat=sorted(nf,key=lambda x:(x.bit_count(),x))

prime=1000003
bs=(2,3,5,7,11,13,17,19,23,29,31)
wt=np.ones(I+1,dtype=np.int64)
for s in range(1,I+1):
    bit=s&-s
    wt[s]=wt[s^bit]*bs[bit.bit_length()-1]%prime
assert np.all((wt[1:]**2)%prime!=1)
def solve(a,b):
    n=len(a)
    w=np.concatenate((a,b),axis=1)
    for i in range(n):
        if not w[i,i]:
            k=next(k for k in range(i+1,n) if w[k,i])
            w[[i,k]]=w[[k,i]]
        w[i,i:]=w[i,i:]*pow(int(w[i,i]),-1,prime)%prime
        if i+1<n:
            w[i+1:,i:]=(w[i+1:,i:]-w[i+1:,i,None]*w[i,i:])%prime
    x=w[:,n:].copy()
    for i in reversed(range(n-1)):
        x[i]=(x[i]-w[i,i+1:n]@x[i+1:])%prime
    assert np.array_equal(a@x%prime,b)
    return x

stats=Counter()
for j in sorted(s for s in mf if not s&g):
    flats=[h for h in flat if not j&~h]
    feasible=[p&I for p in mf[j] if p&g]
    local={}
    for k in flats:
        P=sorted({p&k for p in feasible})
        ix={p:i for i,p in enumerate(P)}
        a=np.array(P,dtype=np.int64)
        V=wt[a[:,None]^a[None,:]]
        inf={(k&~l,p&k) for l in flats for p in nf[l]}
        strata=[]
        for p in P:
            w=0
            for supp,v in inf:
                if not ((p^v)&supp): w|=supp
            assert (w,p&w) in inf
            strata.append(k^w)
        bi=[i for i,h in enumerate(strata) if h==k]
        ui=[i for i,h in enumerate(strata) if h!=k]
        B=[P[i] for i in bi]
        U=[P[i] for i in ui]
        co=np.zeros((len(B),len(U)),dtype=np.int64)
        if U and B:
            co=solve(V[np.ix_(ui,ui)],V[np.ix_(ui,bi)]).T
        sch=(V[np.ix_(bi,bi)]-co@V[np.ix_(ui,bi)])%prime
        local[k]=({p:i for i,p in enumerate(B)},U,co,sch)
        W=np.eye(len(P),dtype=np.int64)
        groups=defaultdict(list)
        for i,(p,h) in enumerate(zip(P,strata)):
            index,un,coeff,_=local[h]
            z=index[p&h]
            d=p&~h
            groups[h].append((i,z,d))
            for u,alpha in zip(un,coeff[z]):
                l=ix[d|u]
                assert strata[l]!=h and not strata[l]&~h
                W[i,l]=-alpha%prime
                stats["strict-stratum correction slots"]+=1
        expected=np.zeros_like(V)
        for h,group in groups.items():
            ii,bb,dd=map(np.array,zip(*group))
            outside=wt[dd[:,None]^dd[None,:]]
            block=local[h][3][np.ix_(bb,bb)]
            expected[np.ix_(ii,ii)]=outside*block%prime
            stats["same-stratum entries"]+=len(group)**2
        actual=((W@V%prime)@W.T)%prime
        assert np.array_equal(actual,expected),(j,k)
        stats["Gram congruences"]+=1
        stats["Gram entries"]+=len(P)**2
        if flats[0]!=j: stats["Gram entries with g parallels"]+=len(P)**2
        if j==0 and k==I: fullB=B
print("Block audit modulo",prime,dict(stats),flush=True)

# Independent integer specialization using only bounded topes and feasible faces.
assert len(fullB)==115
h=np.zeros((115,115),dtype=np.int64)
incidences=Counter()
for j,pp in mf.items():
    if j&g: continue
    dim=4-j.bit_count()
    assert dim>=0
    outside=I^j
    for v in pp:
        if not v&g: continue
        inc=[i for i,p in enumerate(fullB) if not ((p^v)&outside)]
        if inc:
            h[np.ix_(inc,inc)]+=3**dim
            incidences[dim]+=1
sq=[[int(h[i,j])*(-2)**(p^u).bit_count() for j,u in enumerate(fullB)]
    for i,p in enumerate(fullB)]
det=int(DomainMatrix.from_Matrix(Matrix(sq)).det())
target=1
for n,e in ((11,26),(8,16),(6,6),(3,29)):
    target*=((4**n-1)//3)**e
assert det==target
print("Bounded-face counts by dimension:",sorted(incidences.items()))
print("Exact face det S(2) = 1398101^26 * 21845^16 * 1365^6 * 21^29:",
      det==1398101**26*21845**16*1365**6*21**29,"bits:",det.bit_length())
```
