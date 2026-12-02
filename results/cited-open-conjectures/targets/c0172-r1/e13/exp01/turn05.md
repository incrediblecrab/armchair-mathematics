```python
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter, defaultdict
import numpy as np
from pysat.solvers import Solver

# Two competing rim fans. The middle hub-to-hub path is 0--2--1.
# In each sector, grow a twig of depth d from 2 and a rim path with t
# internal vertices. Mark the terminal triangle XYZ in each sector.
def disk(i,j):
    n=3; F=[]; M=[]; paths=[]
    for d,t in (i,j):
        X,Y,Z=range(n,n+3); n+=3
        twig=[2]+list(range(n,n+d)); n+=d
        path=[0]+list(range(n,n+t))+[1]; n+=t
        M.append((X,Y,Z)); paths.append(path)
        F.extend([(X,Y,Z),(0,X,Z),(1,Y,Z),(0,2,X),(2,1,Y),(twig[-1],X,Y)])
        for a,b in zip(twig,twig[1:]):
            F.extend([(a,b,X),(a,b,Y)])
        F.extend((a,b,Z) for a,b in zip(path,path[1:]))
    return F,M,paths[0]+paths[1][-2:0:-1]

def adj(F):
    A=[set() for _ in range(max(map(max,F))+1)]
    for f in F:
        for i,v in enumerate(f): A[v].update((f[i-1],f[(i+1)%3]))
    return A

def actual(F,M):
    n=len(adj(F))
    H=[f for f in F if f not in M]
    for i,f in enumerate(M):
        H.extend((n+i,x,y) for x,y in combinations(f,2))
    return adj(H)

def edges(f): return [tuple(sorted(e)) for e in combinations(f,2)]

def flip(F,M,r):
    A=adj(F); n=len(A)
    S=F+[(n,x,r[i-1]) for i,x in enumerate(r)]
    opp=defaultdict(list)
    for f in S:
        for i,x in enumerate(f):
            opp[tuple(sorted((f[i-1],f[(i+1)%3])))].append(x)
    assert all(len(z)==2 and z[0]!=z[1] for z in opp.values())
    assert n+1-len(opp)+len(S)==2
    ix={e:i+1 for i,e in enumerate(opp)}
    cnf=[]; incoming=defaultdict(list)
    for e,z in opp.items(): incoming[tuple(sorted(z))].append(ix[e])
    for f in S:
        cnf.extend([-ix[e],-ix[g]] for e,g in combinations(edges(f),2))
    k=len(ix); keep={}
    for e in sorted(set(ix)|set(incoming)):
        k+=1; keep[e]=k
        lits=([-ix[e]] if e in ix else [])+incoming[e]
        cnf.append([-k]+lits)
        cnf.extend([k,-p] for p in lits)
    for f in M: cnf.extend([keep[e]] for e in edges(f))
    touched=set().union(*M)
    for v,N in enumerate(A):
        if v in touched: continue
        choices=[]
        for Q in combinations(N,min(3,len(N))):
            es=edges(Q)
            if all(e in keep for e in es):
                k+=1; choices.append(k)
                cnf.extend([-k,keep[e]] for e in es)
        cnf.append(choices)
    with Solver(name='g3',bootstrap_with=cnf) as s:
        if not s.solve(): return False
        pos=set(s.get_model())
    selected={e for e,h in ix.items() if h in pos}
    new=(set(ix)-selected)|{tuple(sorted(opp[e])) for e in selected}
    assert all(sum(e in selected for e in edges(f))<=1 for f in S)
    assert all(set(edges(f))<=new for f in M)
    assert all(v in touched or any(set(edges(Q))<=new for Q in combinations(N,min(3,len(N))))
               for v,N in enumerate(A))
    return True

colors=range(4)
# Fix X,Y,Z to 0,1,2 in one isolated sector. The center is NOT fixed.
# h,g are the two hub colors, m the middle color; a,b are the first and
# last rim-internal colors. For t>=2 all four avoid Z's color and the
# parity subpaths must be proper walks (distance two in the rim path).
pairs=({0,2},{1,2},{0,1})
def kernel(d):
    K=Counter()
    for h,g in product((0,1,3),repeat=2):
        for m in colors:
            for twig in product(colors,repeat=d):
                chain=(m,)+twig
                if d and chain[-2] in (0,1): continue  # leaf sees parent,X,Y
                if any(chain[s-1] in (0,1) and chain[s+1] in (0,1)
                       for s in range(1,d)): continue
                for c in colors:
                    if len({1,2,h,m,c,*twig})<3 or len({0,2,g,m,c,*twig})<3:
                        continue
                    stable=len({0,1,c,h,g})>=3  # Z already sees three outside rim interior
                    for a,b in product((0,1,3),repeat=2):
                        # A deficient contact sees exactly its indicated color pair.
                        bad=int({m,a}<=pairs[0])+2*int({m,b}<=pairs[1])
                        bad+=4*int({h,g}<=pairs[2] and (not twig or twig[0] in pairs[2]))
                        K[h,g,m,a,b,bad,stable]+=1
    return K

def walk(k,eq,L):
    return ((k-1)**L+(-1)**L*(k-1 if eq else -1))//k

def index(h,g,m,mask): return 8*(16*h+4*g+m)+mask

def table(K,t):
    T=np.zeros(512,dtype=object)
    for (h,g,m,a,b,bad,stable),multiplicity in K.items():
        if t=='long':
            # A lower bound simultaneously for all t>=4: paths exist for
            # every endpoint pair at both parity lengths >=2 in K3.
            w=int(stable)
        else:
            L,p=divmod(t,2)
            e,f=(h==g,a==b) if p else (h==b,a==g)
            w=walk(3,e,L+p)*walk(3,f,L)
            if not stable and a in (0,1) and b in (0,1):
                w-=walk(2,e,L+p)*walk(2,f,L)
            assert w>=0
        T[index(h,g,m,bad)]+=multiplicity*w
    return T

perms=list(permutations(colors))
def compatible(T):
    # For each relative terminal permutation, index by the first
    # sector's hub/middle colors and three-bit deficiency mask.
    B=np.zeros((24,512),dtype=object)
    for ip,p in enumerate(perms):
        match=sum(1<<j for j,s in enumerate(pairs) if {p[x] for x in s}==s)
        for k in np.flatnonzero(T):
            k=int(k); c,fail=divmod(k,8)
            h,g,m=c//16,c//4%4,c%4
            base=index(p[h],p[g],p[m],0)
            for mask in range(8):
                if not mask&fail&match:
                    B[ip,base+mask]+=T[k]
    return B

def independent_zero(A):
    cnf=[]
    for v,N in enumerate(A):
        C=[4*v+c+1 for c in colors]
        cnf.append(C)
        cnf.extend([-x,-y] for x,y in combinations(C,2))
        d=min(len(N),3)
        if d:
            for s in combinations(colors,d-1):
                cnf.append([4*x+c+1 for x in N for c in colors if c not in s])
    with Solver(name='m22',bootstrap_with=cnf) as s: return not s.solve()

# Direct exhaustive check, from the centered face list, of the first join.
def direct(A,f):
    free=sorted(set(range(len(A)))-set(f))
    pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
    total=0
    for off in range(0,4**len(free),32768):
        u=np.arange(off,min(off+32768,4**len(free)),dtype=np.uint64)
        C=np.zeros((len(A),len(u)),np.uint8)
        for i,x in enumerate(f): C[x]=i
        for i,x in enumerate(free): C[x]=(u>>(2*i))&3
        ok=np.ones(len(u),bool)
        for N in A:
            seen=np.bitwise_or.reduce(np.uint8(1)<<C[sorted(N)],axis=0)
            ok&=pop[seen]>=min(len(N),3)
        total+=int(ok.sum())
    return 24*total

lengths=(2,3,4,5,6,12,40,100)
T={}; B={}
for d in range(4):
    K=kernel(d)
    for t in (*lengths,'long'):
        T[d,t]=table(K,t)
        B[d,t]=compatible(T[d,t])

def results(i,j):
    per=B[j]@T[i]
    return 24*sum(per),sum(x>0 for x in per)

base=(0,2)
F,M,r=disk(base,base)
v=direct(actual(F,M),M[0])
assert v==results(base,base)[0]
print("Direct reconstruction check",base,base,v,flush=True)

st=Counter(); lo=hi=None; rel=Counter()
for i,j in combinations_with_replacement(product(range(4),lengths),2):
    F,M,r=disk(i,j)
    cert=flip(F,M,r)
    v,p=results(i,j)
    rel[p]+=1
    st[cert]+=1
    if not v:
        assert independent_zero(actual(F,M))
        print("INDEPENDENT ZERO",i,j,F,[F.index(f) for f in M],r,flush=True)
        raise SystemExit
    if lo is None or v<lo[0]: lo=v,i,j,p
    if hi is None or v>hi[0]: hi=v,i,j,p
print("Finite unordered pairs: flip status",dict(st),"relative-permutation counts",dict(sorted(rel.items())))
print("Labeled count extremes",lo,hi)
for i,j in [((0,2),(0,3)),((1,2),(1,2)),((2,3),(3,4)),((3,100),(3,100))]:
    print("Selected pair",i,j,results(i,j))

proof=Counter(); minimum=None
for i,j in combinations_with_replacement(product(range(4),(2,3,'long')),2):
    v,p=results(i,j)
    assert v>0
    proof[p]+=1
    if minimum is None or v<minimum[0]: minimum=v,i,j
print("Uniform classes t=2,3,or >=4 on both rims:",sum(proof.values()),
      "surviving relative permutations",dict(sorted(proof.items())),
      "minimum exact count or certified lower bound",minimum)
```
