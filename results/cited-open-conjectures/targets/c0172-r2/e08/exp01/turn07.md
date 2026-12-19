```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import random, time
import numpy as np

def edge(u,v): return (u,v) if u<v else (v,u)
def face(*vs): return tuple(sorted(vs))
def incidence(F):
    d=defaultdict(list)
    for f in sorted(F):
        for e in combinations(f,2): d[e].append(f)
    return d

# Two generators: disks with a triangulated collar around an inner polygon,
# and disks with a deliberately inserted pair of adjacent off-seam 3-vertices.
def generate(k,j):
    rng=random.Random(9110003*k+j)
    n=10+j%5
    forced=(j//5)%3!=0
    h=n-2*forced
    b=rng.randint(k if forced else k+1,h)
    B=list(range(b))
    def polygon(V):
        V=list(V); out=set()
        while len(V)>3:
            p=rng.randrange(len(V))
            out.add(face(V[p-1],V[p],V[(p+1)%len(V)])); V.pop(p)
        out.add(face(*V))
        return out
    if h-b>=3 and rng.randrange(4):
        d=rng.randint(3,h-b)
        F=polygon(range(b,b+d))
        # Nondegenerate annulus: start with paired triangles at indices
        # (0,0); shuffle the remaining steps without revisiting a rung.
        moves=[0]*(b-1)+[1]*(d-1)
        rng.shuffle(moves)
        moves=[0,1]+moves
        a=z=0; seen=set(); ann=set()
        for side in moves:
            if (a%b,z%d) in seen: break
            seen.add((a%b,z%d))
            if side==0:
                ann.add(face(a%b,(a+1)%b,b+z%d)); a+=1
            else:
                ann.add(face(a%b,b+z%d,b+(z+1)%d)); z+=1
        if len(ann)==b+d and len(seen)==b+d:
            F.update(ann); start=b+d
        else:
            F=polygon(B); start=b
    elif b<h and rng.randrange(2):
        F={face(i,(i+1)%b,b) for i in B}; start=b+1
    else:
        F=polygon(B); start=b
    for v in range(start,h):
        E=incidence(F)
        ins=sorted(e for e,fs in E.items() if len(fs)==2)
        if ins and rng.randrange(3)!=0:
            e=rng.choice(ins)
            for f in E[e]:
                x=next(x for x in f if x not in e)
                F.remove(f); F.update(face(x,u,v) for u in e)
        else:
            f=rng.choice(sorted(F)); F.remove(f)
            F.update(face(x,y,v) for x,y in combinations(f,2))
    for _ in range(rng.randrange(2*n+1)):
        E=incidence(F); flips=[]
        for (u,v),fs in E.items():
            if len(fs)==2:
                x,y=[next(w for w in f if w!=u and w!=v) for f in fs]
                if edge(x,y) not in E: flips.append((u,v,x,y,fs))
        if not flips: break
        u,v,x,y,fs=rng.choice(flips)
        F.difference_update(fs); F.update((face(x,y,u),face(x,y,v)))
    if forced:
        i=rng.randrange(b)
        u,v=B[i],B[(i+1)%b]
        for z in (n-2,n-1):
            f,=incidence(F)[edge(u,v)]
            x=next(w for w in f if w!=u and w!=v)
            F.remove(f); F.update((face(u,z,x),face(v,z,x)))
            B.insert(B.index(u)+1,z); u=z
    d=Counter(v for e in incidence(F) for v in e)
    def score(p):
        return (sum(d[x]==d[y]==3 for x,y in zip(p[k:],p[k+1:])),
                sum(d[v]==3 for v in p[k:]))
    opts=[B[i:]+B[:i] for i in range(len(B))]
    mx=max(map(score,opts))
    B=rng.choice([p for p in opts if score(p)==mx])
    ix={v:i for i,v in enumerate(B+sorted(set(range(n))-set(B)))}
    F=tuple(sorted(face(*(ix[v] for v in f)) for f in F))
    E=incidence(F)
    assert n-len(E)+len(F)==1 and all(len(fs) in (1,2) for fs in E.values())
    assert {e for e,fs in E.items() if len(fs)==1}=={edge((i-1)%len(B),i) for i in range(len(B))}
    return n,len(B),F

@lru_cache(None)
def words(k):
    if k==1: return ((0,),)
    return tuple(p+(c,) for p in words(k-1) for c in range(min(4,max(p)+2)))

@lru_cache(None)
def basis(k):
    W=words(k); P=[[0]*4 for _ in range(k)]
    for j,w in enumerate(W):
        for v,c in enumerate(w): P[v][c]|=1<<j
    return (1<<len(W))-1,P

@lru_cache(None)
def used(n):
    if not n: return np.array(0,dtype=np.uint8)
    return used(n-1)[...,None] | np.array([1,2,4,8],dtype=np.uint8)

@lru_cache(None)
def table(k,p,t):
    full,P=basis(k); L=[full]*16
    for S in combinations(range(4),t-1):
        m=sum(1<<c for c in S)
        a=0
        for v in p:
            for c in range(4):
                if c not in S: a|=P[v][c]
        for u in range(16):
            if not u&~m: L[u]&=a
    return np.array(L,dtype=object)

def project(k,A):
    a=basis(k)[0]
    for q,b in A:
        if not q: a &= b
    A=[(q,b) for q,b in A if q]
    while a and A:
        vs={v for q,b in A for v in q}
        x=min(vs,key=lambda v:(len({w for q,b in A if v in q for w in q}),v))
        bucket=[(q,b) for q,b in A if x in q]
        A=[(q,b) for q,b in A if x not in q]
        V=sorted({w for q,b in bucket for w in q})
        z=None
        for q,b in bucket:
            b=b.reshape(tuple(4 if v in q else 1 for v in V))
            z=b if z is None else z&b
        z=np.bitwise_or.reduce(z,axis=V.index(x)); V.remove(x)
        if V: A.append((tuple(V),z))
        else: a &= int(z)
    return a

def shore(k,D):
    n,b,F=D; E=incidence(F)
    N=[tuple(sorted(w for e in E if v in e for w in e if w!=v)) for v in range(n)]
    fm=[sum(1<<v for v in f) for f in F]
    @lru_cache(None)
    def fac(t,scope):
        q=tuple(v for v in scope if v>=k)
        L=table(k,tuple(v for v in scope if v<k),t)
        return (q,L[used(len(q))]) if q else ((),int(L[0]))
    masks={sum(1<<i for i,f in enumerate(fm) if not f&(u<<k)) for u in range(1<<(n-k))}
    rows={}
    for m in sorted(masks,reverse=True):
        t=0; neq=set(); A=[]
        for i,f in enumerate(F):
            if m>>i&1: t|=fm[i]; neq.update(combinations(f,2))
        for v in range(k,n):
            if not (t>>v&1):
                if len(N[v])<=3: neq.update(combinations(N[v],2))
                else: A.append(fac(3,N[v]))
        w=project(k,A+[fac(2,e) for e in sorted(neq)])
        rows.setdefault((w,t%(1<<k)),m)
    R=[]
    for (w,t),m in sorted(rows.items(),key=lambda z:(z[0][0].bit_count(),-z[0][1].bit_count())):
        if not any((a&w)==a and (u&t)==t for a,u,_ in R): R.append((w,t,m))
    C=tuple(e for e in E if e[1]<k and e[1]>e[0]+1)
    return C,R,len(masks),any(len(N[i])==len(N[i+1])==3 for i in range(k,b-1))

def catalog(k):
    full=basis(k)[0]
    @lru_cache(None)
    def cell(V):
        return sum(1<<i for i,w in enumerate(words(k))
                   if all(w[a]!=w[b] for a,b in zip(V,V[1:]+V[:1]))
                   and (len(V)==3 or len({w[a] for a in V})<=3))
    @lru_cache(None)
    def disks(a,b):
        if b==a+1: return [(full,())]
        out=[]
        for m in range(1,1<<(b-a-1)):
            V=(a,)+tuple(x for x in range(a+1,b) if m>>(x-a-1)&1)+(b,)
            A=[(cell(V),(V,))]
            for i,j in zip(V,V[1:]):
                A=[(p&q,F+G) for p,F in A for q,G in disks(i,j)]
            out+=A
        return out
    raw=disks(0,k-1)
    minimal=[]
    for a in sorted({s for s,_ in raw},key=int.bit_count):
        if not any(a&b==b for b in minimal): minimal.append(a)
    aux=[]
    for w,cells in raw:
        C={edge(i,j) for f in cells for i,j in zip(f,f[1:]+f[:1]) if abs(i-j)>1}
        aux.append((w,sum(1<<(x*k+y) for x,y in C),cells))
    return minimal,aux

def permute(a,perm):
    out=0
    while a:
        x=a&-a; out|=perm[x.bit_length()-1]; a-=x
    return out

def run(k):
    st=time.monotonic(); minimal,aux=catalog(k); counts=Counter()
    W=words(k); ix={w:i for i,w in enumerate(W)}
    def canon(w):
        p={}; return tuple(p.setdefault(c,len(p)) for c in w)
    rp=[1<<ix[canon(w[::-1])] for w in W]; tp=[1<<(k-1-i) for i in range(k)]
    @lru_cache(None)
    def rev(w): return permute(w,rp)
    @lru_cache(None)
    def certificates(w): return any(w&a==a for a in minimal)
    @lru_cache(None)
    def disjoint_aux(w): return tuple((C,f) for b,C,f in aux if not w&b)
    groups=[{},{}]; examples=[]; unique=set()
    for j in range(4500):
        D=generate(k,j)
        if D in unique: continue
        unique.add(D)
        C,R,sm,adj=shore(k,D); n,bd,F=D
        counts.update(shores=1,interior=int(n>bd),adj3=int(adj),saturated=sm,
                      markings=1<<len(F),frontier=len(R))
        for w,t,m in R:
            pos=certificates(w)
            counts['not_certified']+=not pos
            for flag,g in enumerate(groups):
                a,u=(rev(w),permute(t,tp)) if flag else (w,t)
                ch=sum(1<<(x*k+y) for x,y in (((k-1-y,k-1-x) for x,y in C) if flag else C))
                if not pos:
                    bad=disjoint_aux(a)
                    if flag==0 and len(examples)<4: examples.append((j,m,w.bit_count(),len(bad)))
                    if bad: counts['raw_aux_miss_orientations']+=1
                    for A,f in bad:
                        if not A&ch:
                            print("HIT catalog",k,"left",D,"mark",m,"reverse_left",flag,
                                  "right polygon cells",f,
                                  "hub every nontriangle; pad right core to 14 by stellations, then mark every face",flush=True)
                            return True
                key=n,ch,a,u,pos
                if key in g: g[key][0]+=1
                else: g[key]=[1,j,m]
    print("k",k,"distinct labeled shores from 4500",dict(counts),
          "auxiliaries",len(aux),"minimal",len(minimal),"uncertified examples",examples,
          "seconds",round(time.monotonic()-st,2),flush=True)
    full=(1<<k)-1; tests=ones=0; best=None
    for flag,right in enumerate(groups):
        # If both have positive certificates their intersection is nonempty
        # by the four-color theorem, independent of auxiliary chord overlaps.
        hard=[p for p in right.items() if not p[0][-1]]
        for (n,C,w,t,pos),(z,i,m) in groups[0].items():
            for (N,A,b,u,ok),(Z,j,M) in (hard if pos else right.items()):
                if n+N-k<=14 or C&A or t|u!=full: continue
                x=w&b; s=x.bit_count(); tests+=z*Z
                if s==1: ones+=z*Z
                if best is None or s<best[0]: best=(s,i,m,j,M,flag)
                if not s:
                    print("HIT sampled pair",k,generate(k,i),m,generate(k,j),M,flag,flush=True)
                    return True
    print("k",k,"eligible ordered pairs requiring direct intersection",tests,
          "singleton intersections among them",ones,"minimum",best,
          "seconds",round(time.monotonic()-st,2),flush=True)
    return False

for k in (6,7,8):
    if run(k): break
```
