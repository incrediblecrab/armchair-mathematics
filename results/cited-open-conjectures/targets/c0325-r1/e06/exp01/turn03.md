```python
from itertools import combinations as cc, product
from collections import defaultdict, Counter
from functools import lru_cache as cache
from math import comb
import time, json, zlib, base64
import numpy as np

start=time.monotonic()
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
pc=int.bit_count
def sec(n,L):
    taken={ij for m in L for ij in cc(bits(m),2)}
    return tuple(L)+tuple((1<<i)|(1<<j) for i,j in cc(range(n),2) if (i,j) not in taken)
def ext(n,L):
    lines=sec(n,L)
    def visit(j,used,S):
        yield tuple(sorted([m for m in L if m not in S]+[m|(1<<n) for m in S]))
        for z in range(j,len(lines)):
            m=lines[z]
            if not m&used:
                yield from visit(z+1,used|m,S+(m,))
    yield from visit(0,0,())
def sig(n,L,marked):
    points=range(n)
    inc=[[] for _ in points]
    pair=[[0]*n for _ in points]
    for m in L:
        T=tuple(bits(m))
        for i in T:
            inc[i].append(T)
            for j in T:
                if i!=j: pair[i][j]=m
    col=tuple(int(marked and i==n-1) for i in points)
    while True:
        s=tuple((col[i],tuple(sorted(tuple(sorted(col[j] for j in T)) for T in inc[i]))) for i in points)
        idx={t:k for k,t in enumerate(sorted(set(s)))}
        c=tuple(idx[t] for t in s)
        if len(set(col))==len(idx): return tuple(sorted(s)),(c,pair)
        col=c
def iso(A,B):
    c,P=A; d,Q=B
    n=len(c); pts=range(n)
    cand=[[j for j in pts if c[i]==d[j]] for i in pts]
    order=sorted(pts,key=lambda i:(len(cand[i]),-sum(map(bool,P[i]))))
    f=[-1]*n
    def visit(k,used):
        if k==n: return True
        i=order[k]
        for j in cand[i]:
            if used>>j&1: continue
            for z in range(k):
                h=order[z]; a=P[i][h]; b=Q[j][f[h]]
                if pc(a)!=pc(b) or (a and any(((a>>q)^(b>>f[q]))&1 for q in order[:z])): break
            else:
                f[i]=j
                if visit(k+1,used|(1<<j)): return True
        return False
    return visit(0,0)
def unique(n,source,marked=False):
    buckets=defaultdict(list)
    for L in source:
        key,A=sig(n,L,marked); group=buckets[key]
        if not any(iso(A,B) for B in group):
            group.append(A); yield L
def skeleton(n,L):
    p=1<<n
    par=[m^p for m in L if m&p]
    par.extend(1<<i for i in bits((p-1)^sum(par)))
    fin=[m for m in sec(n,[m for m in L if not m&p]) if not any(m&g==m for g in par)]
    return tuple(sorted(par)),tuple(sorted(fin))
def admiss(n,s):
    return len(s[1])>=17-n and all(sum(m>>i&1 for m in s[1])<=15-n for i in range(n))
def profile(s):
    return tuple(tuple(sorted(Counter(map(pc,lines)).items())) for lines in s)
S={}; G={}; base=[()]
for n in range(2,9):
    base=list(unique(n+1,(E for L in base for E in ext(n,L))))
    k=n+1
    if k in (8,9):
        S[k]=[skeleton(k,E) for L in base for E in unique(k+1,
              (T for T in ext(k,L) if admiss(k,skeleton(k,T))),True)]
        G[k]=defaultdict(list)
        for i,s in enumerate(S[k]): G[k][profile(s)].append(i)
        print("reconstructed",k,len(S[k]),"profiles",len(G[k]),flush=True)

def C(n,k): return comb(n,k) if 0<=k<=n else 0
def g(m): return 3-m if m>=2 else 0
def vec(xs): return np.array(xs,dtype=np.int32)
tests=[(u,v,h) for h in (0,1) for u in range(2-h,9) for v in range(2-h,10)]
@cache(None)
def line(a,b,hp):
    return vec([sum(g(i+j+h*hp)*C(a,i)*C(8-a,u-i)*C(b,j)*C(9-b,v-j)
              for i in range(a+1) for j in range(b+1)) for u,v,h in tests])
o=line(1,1,0)
def contribution(n,prof):
    z=np.zeros_like(o)
    for k,c in prof[0]:
        z+=c*(line(k,0,1) if n==8 else line(0,k,1))
    for k,c in prof[1]:
        z+=c*((line(k,1,0) if n==8 else line(1,k,0))-k*o)
    return z
P={n:list(G[n]) for n in S}
V={n:np.stack([contribution(n,p) for p in P[n]]) for n in S}
offset=72*o-vec([3*C(8,u)*C(9,v) for u,v,h in tests])
pairs=[(P[8][a],P[9][int(b)]) for a,row in enumerate(V[8])
       for b in np.flatnonzero(np.all(V[9]+row+offset>=0,axis=1))]
print("averaged",len(pairs),sum(len(G[8][p])*len(G[9][q]) for p,q in pairs),flush=True)

@cache(None)
def mono(n,i):
    par,fin=S[n][i]
    x=np.arange(1<<(n+1)); bc=vec([pc(j) for j in range(len(x))])
    score=np.zeros_like(bc); rk=bc>=3
    for m in tuple(m|(1<<n) for m in par)+fin:
        k=bc[x&m]; score+=np.where(k>=2,3-k,0)
        rk &= (x&~m)!=0
    return bool(np.all(score[rk]>=3))
@cache(None)
def matrices(n):
    x=np.arange(1<<n)
    bc=vec([pc(j) for j in range(len(x))])
    return x,bc,vec([[(m>>i)&1 for i in range(n)] for m in x.tolist()])
@cache(None)
def metrics(n,i):
    par,fin=S[n][i]; x,r,M=matrices(n)
    tab=vec([g(k) for k in range(n+2)])
    hpar=[sum(tab[r[x&m]+h] for m in par) for h in (0,1)]
    f0=sum(tab[r[x&m]] for m in fin)
    f1=sum(tab[r[x&m]+1]-r[x&m] for m in fin)
    cap=[17-n-sum(m>>i&1 for m in fin) for i in range(n)]
    return hpar,f0,f1,cap
@cache(None)
def profiles_at(cap,fin):
    def rec(j,left,T):
        if j==len(fin):
            if any(T): yield T
        else:
            k,c=fin[j]
            for a in range(min(c,left//k)+1):
                yield from rec(j+1,left-a*k,T+(a,))
    return tuple(rec(0,cap,()))
@cache(None)
def hyper(b,k,v,j):
    return C(k,j)*C(b-k,v-j)
@cache(None)
def passes(n,i,opp):
    # For every fixed own-color subset U and every opposite sample size v,
    # average Melchior only over the opposite color. The unknown correction is
    # additive in the size profiles of secants owned by the points in U.
    b=17-n
    hp,f0,f1,cap=metrics(n,i)
    par,fin=opp
    pats=[profiles_at(z,fin) for z in cap]
    if not all(pats): return False
    counts=vec([c for k,c in fin])
    if sum(k*c for k,c in fin)>sum(cap): return False
    x,r,M=matrices(n); oppk=[k for k,c in fin]
    w=vec([[sum((j+1)*hyper(b,k,v,j) for j in range(2,k+1))
             for v in range(1,b+1)] for k in oppk])
    total=counts@w
    bound=np.empty((len(x),b),dtype=np.int32)
    for v in range(1,b+1):
        den=C(b,v); incl=C(b-1,v-1)
        raw=(r*v-3)*den + (den-incl)*f0 + incl*f1
        raw+=sum(c*sum(g(j)*hyper(b,k,v,j) for j in range(k+1)) for k,c in fin)
        for h in (0,1):
            z=raw+den*hp[h]+sum(c*sum(g(j+h)*hyper(b,k,v,j) for j in range(k+1)) for k,c in par)
            ok=(r>=2-h)&(v>=2-h)
            if h==0: bound[:,v-1]=np.where(ok,z,10000000)
            else: bound[:,v-1]=np.minimum(bound[:,v-1],np.where(ok,z,10000000))
    domains=[]
    for j,T in enumerate(pats):
        A=vec(T); W=A@w; mask=1<<j
        keep=np.all((W<=bound[mask]) & (total-W<=bound[-1-mask]),axis=1)
        if not np.any(keep): return False
        domains.append((A[keep],W[keep]))
    lo=vec([W.min(axis=0) for A,W in domains])
    hi=vec([W.max(axis=0) for A,W in domains])
    if np.any(np.maximum(M@lo,total-(M@hi)[::-1])>bound): return False

    # Decide feasibility of the one-color projection, including the total
    # numbers of finite secants of each size. Test subset inequalities as soon
    # as every point on either side of the subset has been assigned.
    order=sorted(range(n),key=lambda j:len(domains[j][0]))
    sub=[0]; steps=[]
    for j in order:
        add=[s|(1<<j) for s in sub]
        steps.append((bound[add],total-bound[[-1-s for s in add]]))
        sub+=add
    tail_lo=[None]*(n+1); tail_hi=[None]*(n+1)
    tail_lo[n]=tail_hi[n]=np.zeros_like(counts)
    for k in reversed(range(n)):
        A,W=domains[order[k]]
        tail_lo[k]=tail_lo[k+1]+A.min(axis=0)
        tail_hi[k]=tail_hi[k+1]+A.max(axis=0)
    def search(k,remain,sums):
        if k==n: return True
        A,W=domains[order[k]]
        ub,lb=steps[k]
        for a,wj in zip(A,W):
            t=remain-a
            if np.any(t<tail_lo[k+1]) or np.any(t>tail_hi[k+1]): continue
            new=sums+wj
            if np.any(new>ub) or np.any(new<lb): continue
            if search(k+1,t,np.vstack((sums,new))): return True
        return False
    return search(0,counts,np.zeros((1,b),dtype=np.int32))

res=[]; raw=0
for p,q in pairs:
    R=[i for i in G[8][p] if mono(8,i)]
    B=[j for j in G[9][q] if mono(9,j)]
    raw+=len(R)*len(B)
    if R and B:
        R=[i for i in R if passes(8,i,q)]
        if R:
            B=[j for j in B if passes(9,j,p)]
            res.extend(product(R,B))
print("one-color Melchior",raw,"fixed-subset owner-profile projection",len(res),
      "distinct skeletons",*[len({ab[k] for ab in res}) for k in (0,1)],
      "seconds",round(time.monotonic()-start,1),flush=True)

# Carry data through stdout: run directories do not persist across turns.
# A skeleton needs only its nonsingleton parallel classes and its finite
# secants of size >=3. All other pairs not on these are finite two-secants.
data=[]
indices=[]
for k,n in enumerate((8,9)):
    ids=sorted({ab[k] for ab in res})
    ix={i:j for j,i in enumerate(ids)}
    indices.append(ix)
    data.append([[[m for m in S[n][i][0] if pc(m)>1],
                  [m for m in S[n][i][1] if pc(m)>2]] for i in ids])
data.append([[indices[0][i],indices[1][j]] for i,j in res])
blob=base64.b85encode(zlib.compress(json.dumps(data,separators=(",",":")).encode(),9)).decode()
print("portable catalog length",len(blob))
if len(blob)<24000: print(blob)
else: print("first portable shard (first 25 pairs)",repr([(S[8][i],S[9][j]) for i,j in res[:2]]))
```
