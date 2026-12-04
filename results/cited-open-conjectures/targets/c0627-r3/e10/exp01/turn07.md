```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
import numpy as np

# Finish the six one-five-prefix profiles from turn 6.
profiles = [
    ((1,2,2,5,3,4,4,4), 218000), ((0,2,3,5,4,4,3,4), 78800),
    ((2,2,2,4,2,4,4,5), 171000), ((1,2,3,4,3,4,3,5), 219000),
    ((0,2,4,4,4,4,2,5), 75200), ((0,3,3,4,4,3,3,5), 79600)]
V = np.array(list(product(range(5),repeat=4)),dtype=np.int16)
wt = np.array([125,25,5,1],dtype=np.int16)
P = np.array([[(u>>i)&1 for i in range(3)] for u in range(8)],dtype=np.int16)
site = list(map(int,P@wt[:3]))
dirs = np.array([v for v in V if next((a for a in v if a),0)==1])
kern = np.array([np.flatnonzero(V@v%5==0) for v in dirs])
planes = np.array([np.flatnonzero(V[::5,:3]@v[:3]%5==0) for v in dirs if v[3]==0])
sub = (((V[None,:]-V[:,None])%5)@wt).astype(np.intp)
add = (((V[None,:]+V[:,None])%5)@wt).astype(np.intp)

def indexed(B,n):
    D=np.zeros((625,n+1),dtype=np.int64)
    D[0,0]=1
    for i,g in enumerate(B):
        j=min(n,i+1)
        D[:,1:j+1]+=D[sub[g],:j]
    assert list(D.sum(axis=0))==[comb(len(B),k) for k in range(n+1)]
    return D

def verify36(S):
    N=int(indexed(S,20)[0,20])
    tot=0
    for proj in (V[list(S)]@dirs.T%5).T:
        A=np.zeros((21,5),dtype=np.int64)
        A[0,0]=1
        for g in proj:
            A[1:]+=np.roll(A[:-1],int(g),axis=1)
        tot+=int(A[20,0])
    assert tot==31*comb(36,20)+125*N
    return N,tot

# Independent threshold check on a fully specified completion of the turn-5 near miss.
S=[1]*4+[2]*3+[125]*4+[25]*4+[5]*4+[30]+[34]*4+[159]
assert not (V[S].sum(axis=0)%5).any()
S += [9]+[125]*4
assert indexed(S,20)[0,20]==0
path=[]
while len(S)<36:
    D=indexed(S,20)
    g=int(np.argmin(D[sub[:,0],19]))
    path.append((g,int(D[0,20]+D[sub[g,0],19])))
    S.append(g)
print("turn-5 near miss, six greedy additions (base-5 site,N20)",path,
      "final (N20,sum projections)",verify36(S),flush=True)

# Exact positivity DP: bit 625*s+v records whether the indexed count is positive.
# Each individual indexed term contributes a take-or-leave update.
one=(1<<625)-1
rep=sum(1<<(625*s) for s in range(12))
take=one*rep
wrap={}
for i,stride in enumerate(map(int,wt)):
    for a in range(1,5):
        hi=sum(1<<int(j) for j in np.flatnonzero(V[:,i]>=5-a))
        wrap[i,a]=((one^hi)*rep,hi*rep,a*stride,(5-a)*stride)
ops=[tuple(wrap[i,int(a)] for i,a in enumerate(v) if a) for v in V]
km=[sum(1<<int(i) for i in K) for K in kern]
def extend(R,terms):
    for g in terms:
        z=R&take
        for lo,hi,f,b in ops[g]:
            z=((z&lo)<<f)|((z&hi)>>b)
        R|=z<<625
    return R
def certify(R):
    for s in range(6,13):
        if (R>>(625*s))&one==one:
            return ("full",s-5)
    holes=one^((R>>6250)&one)
    if any(not (holes&k) for k in km):
        return ("kernel",)
    return ("search",)
def crosscheck(B,R):
    assert not (V[list(B)].sum(axis=0)%5).any()
    D=indexed(B,12)
    assert D[0,5]==0
    for s in range(13):
        assert (R>>(625*s))&one==sum(1<<int(v) for v in np.flatnonzero(D[:,s]))

def grow(B):
    D=indexed(B,20)
    assert D[0,20]==0
    F=D[:,6:17].T.copy()
    assert np.array_equal(F,D[sub[:,0],19:8:-1].T)
    counts=[1]+[0]*11
    def visit(P,M,C):
        l=len(P)+1
        counts[l]+=len(C)
        if l==11:
            S=B+P+(int(C[0]),)
            N,pr=verify36(S)
            print("threshold survivor",S,N,pr,flush=True)
            assert N==0
            raise SystemExit
        for i,g in enumerate(C):
            t=C[i:]
            legal=t[M[1,add[g,t]]==0]
            if len(legal):
                visit(P+(int(g),),M[:-1]+M[1:][:,add[g]],legal)
    C=np.flatnonzero(F[0]==0)
    if len(C):
        visit((),F,C)
    return tuple(counts)

G={n:defaultdict(list) for n in range(6)}
for n in G:
    for h in combinations_with_replacement(range(5),n):
        # Normalize the unique five-fibre sum to 1 by height scaling.
        if sum(h)%5 != int(n==5):
            continue
        L=[{0}]+[set() for _ in h]
        for a in h:
            for j in range(n,0,-1):
                L[j].update((x+a)%5 for x in L[j-1])
        G[n][tuple(len(v)-1 for v in L)].append(h)

total=Counter()
trees=Counter()
for m,expected in profiles:
    u5=m.index(5)
    small=[u for u,n in enumerate(m) if 0<n<5]
    for A in combinations(small,4):
        d=P[list(A[1:])]-P[A[0]]
        if int(d[0]@np.cross(d[1],d[2]))%5:
            break
    rest=[u for u in small if u not in A]
    b=rest[0]
    shifts=[]
    for mu in product(range(5),repeat=len(rest)-1):
        mb=(-1-sum(m[u]*a for u,a in zip(rest[1:],mu)))*pow(m[b],-1,5)%5
        shifts.append((mb,)+mu)

    pat=np.array(list(product(*(range(n+1) for n in m))),dtype=np.int16)
    s=pat.sum(axis=1)
    ix=(s>=6)&(s<=12)
    pat,s=pat[ix],s[ix]
    key=(s-6)*125+((pat@P)%5)@np.array([25,5,1],dtype=np.int16)
    scores=[{w:np.array(w,dtype=np.int8)[pat[:,i]] for w in G[n]}
            for i,n in enumerate(m)]

    @lru_cache(maxsize=1024)
    def base(B0):
        return extend(1,B0)

    loc=Counter()
    for ws in product(*(G[n] for n in m)):
        c=sum(max(ws[u])>0 for u in small)
        if not 1<=c<=3:
            continue
        score=sum(d[w] for d,w in zip(scores,ws))
        hit=np.bincount(key[score>=4],minlength=875).reshape(7,125)>0
        if hit.all(axis=1).any() or hit[4,planes].all(axis=1).any():
            continue
        for hs in product(*(G[n][w] for n,w in zip(m,ws))):
            B0=tuple(site[u]+a for u in A+(u5,) for a in hs[u])
            R0=base(B0)
            for mu in shifts:
                tail=tuple(site[u]+(a+t)%5 for u,t in zip(rest,mu) for a in hs[u])
                R=extend(R0,tail)
                cert=certify(R)
                if cert not in loc or cert==("search",):
                    crosscheck(B0+tail,R)
                loc[cert]+=4
                if cert==("search",):
                    counts=grow(B0+tail)
                    trees[counts]+=4
                    if counts[9]:
                        print("nine-term progress seed",B0+tail,counts,flush=True)
    assert sum(loc.values())==expected,(m,loc,expected)
    total.update(loc)
    print("profile",m,"labelled residual certificates",dict(loc),flush=True)
assert sum(total.values())==841600
print("all newly resolved",sorted(total.items()),"exhaustive DFS trees",dict(trees))
```
