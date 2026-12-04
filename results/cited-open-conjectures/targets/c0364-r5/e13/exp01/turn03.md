```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from time import monotonic

reps = """
0/1/5 0/2/4 0/3/3 1/1/4 1/2/3 2/2/2
02/02/35 02/03/25 02/04/15 02/05/05 02/13/24 02/14/14 03/03/15 03/03/24 03/04/05 03/04/14 03/13/14 04/04/04 04/04/13 13/13/13
003/024/135 003/025/035 004/024/035 004/025/025 024/024/033 024/024/114
0024/0024/0255 0035/0035/0035
""".split()
atoms = {a for rep in reps for a in permutations(rep.split("/"))}
atoms.update([("6","0","0"),("0","6","0")])
atoms = sorted(atoms)
assert len(atoms)==114

def pack(s):
    return sum(sum(int(h)>=j for h in s) << (8*(j-1)) for j in range(1,7))
@cache
def rows(s):
    return tuple((s>>(8*j))&255 for j in range(6))
B = [(len(a[0]),*map(pack,a)) for a in atoms]
def boundary(ids,q):
    t,x,y,z = (sum(m*B[i][h] for i,m in zip(ids,q)) for h in range(4))
    return (t,*sorted((x,y,z)))
def parts(key):
    t,*arms = key
    u,l,h = sorted(map(rows,arms),key=lambda p:(sum(p),p))
    return l,u,tuple(t-x for x in h[::-1])
def tr(p):
    return tuple(sum(x>=i for x in p) for i in range(1,max(p,default=0)+1))
def scaled(b,m):
    return tuple(tuple(m*x for x in p) for p in b)

# Exact LR row enumeration for arbitrary ranks. At the start of row r,
# u[j] is the used content of letter j+1. p[j] is the last column in
# the preceding row occupied by the inner shape or a letter <=j.
def lr(L,U,N):
    N = tuple(v for v in N if v)
    U = tuple(v for v in U if v)
    n,k = len(N),len(U)
    L = tuple(v for v in L if v)
    if len(L)>n or k>n or sum(L)+sum(U)!=sum(N):
        return 0
    L += (0,)*(n-len(L))
    if any(v>w for v,w in zip(L,N)):
        return 0
    if not k:
        return int(L==N)
    cols = 0
    future = [0]*n
    for r in reversed(range(n)):
        future[r] = cols.bit_count()
        cols |= (1<<N[r])-(1<<L[r])

    @cache
    def fill(r,u,p):
        if r==n-1:
            pos=L[r]
            for j in range(k):
                x=U[j]-u[j]
                if x<0 or (j and x>u[j-1]-u[j]):
                    return 0
                pos+=x
                if pos>p[j]:
                    return 0
            return int(pos==N[r])
        f=n-r-1
        top=min(k,r+1)
        low,high=[],[]
        for j in range(k):
            a=max(0,U[j]-u[j]-future[r],U[j+f]-u[j] if j+f<k else 0)
            b=min(U[j]-u[j],u[j-1]-u[j] if j else N[r]-L[r])
            if j>=top:
                b=0
            if a>b:
                return 0
            if j<top:
                low.append(a)
                high.append(b)
        slo,shi=[0]*(top+1),[0]*(top+1)
        for j in reversed(range(top)):
            slo[j]=slo[j+1]+low[j]
            shi[j]=shi[j+1]+high[j]
        if not slo[0]<=N[r]-L[r]<=shi[0]:
            return 0
        v=list(u)
        ends=[L[r]]+[N[r]]*k
        def letters(j,pos):
            if j==top:
                return fill(r+1,tuple(v),tuple(ends))
            a=max(low[j],N[r]-pos-shi[j+1])
            b=min(high[j],N[r]-pos-slo[j+1],p[j]-pos)
            h=r+k-1-j
            if h<n:
                a=max(a,N[h]-pos)
            ans=0
            for x in range(a,b+1):
                ends[j+1]=pos+x
                v[j]=u[j]+x
                ans+=letters(j+1,pos+x)
            return ans
        return letters(0,L[r])
    ans=fill(0,(0,)*k,(N[0],)*(k+1))
    fill.cache_clear()
    return ans

E = [[sum(x>y for s,t in zip(a,b) for x in s for y in t)
      -len(a[0])*len(b[0])+(i==j) for j,b in enumerate(atoms)] for i,a in enumerate(atoms)]
assert all(min(r)>=0 and r[i]==0 for i,r in enumerate(E))

# For two cycles take the all-ones plane tested on the way to the
# 3-dimensional threshold. For one cycle also test its *first* plane:
# double every vertex of the cycle but not the off-cycle vertex.
groups=defaultdict(Counter)
for i,j,k in combinations(range(114),3):
    ids=(i,j,k)
    if not any("0" in atoms[h][2] for h in ids):
        continue
    a,b,c,d,e,f=E[i][j],E[j][i],E[i][k],E[k][i],E[j][k],E[k][j]
    cyc=((3,a*b),(5,c*d),(6,e*f),(7,a*e*d+c*f*b))
    tot=sum(cnt for _,cnt in cyc)
    if tot not in (1,2):
        continue
    mask=next(s for s,cnt in cyc if cnt)
    q=tuple(2 if tot==1 and mask&(1<<v) else 1 for v in range(3))
    groups[boundary(ids,q)][tot]+=1

print("minimal plane boundaries modulo arm symmetry:",len(groups),
      "support instances:",dict(sum(groups.values(),Counter())),flush=True)
unit_by_class=Counter()
stretched=Counter()
unique_by_class=Counter()
unique_stretched=Counter()
examples={}
start=monotonic()
for n,(key,mult) in enumerate(groups.items(),1):
    b=parts(key)
    c=lr(*b)
    for cls,num in mult.items():
        unit_by_class[cls,c]+=num
    if c==3:
        conj=tuple(map(tr,b))
        assert lr(*conj)==3
        f2=lr(*scaled(conj,2))
        unique_stretched[f2]+=1
        for cls,num in mult.items():
            stretched[cls,f2]+=num
            unique_by_class[cls,f2]+=1
            examples.setdefault((cls,f2),conj)
        if f2 not in (5,6):
            print("COUNTEREXAMPLE conjugated partitions, F(1), F(2):",conj,c,f2,flush=True)
            break
    if n%2500==0:
        print("boundaries done",n,"seconds",round(monotonic()-start,1),
              "F(2) among base-three boundaries",dict(unique_stretched),flush=True)
else:
    assert sum(unit_by_class.values())==34243+34824
    assert sum(v for (cls,f2),v in unique_by_class.items() if cls==2)==4048
    print("ALL MINIMAL PLANES COMPLETE")
print("unit counts (simple-cycle count at ones, c):",sorted(unit_by_class.items()))
print("doubled base-three support instances:",sorted(stretched.items()))
print("doubled distinct base-three boundaries by class:",sorted(unique_by_class.items()))
print("doubled distinct base-three boundaries after merging classes:",dict(unique_stretched))
print("explicit conjugated examples:",examples)
```
