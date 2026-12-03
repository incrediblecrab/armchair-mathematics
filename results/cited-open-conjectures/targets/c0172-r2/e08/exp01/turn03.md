```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import random, time
import numpy as np

def edge(x,y): return (x,y) if x<y else (y,x)
def triangle(x,y,z): return tuple(sorted((x,y,z)))
def incidence(F):
    E=defaultdict(list)
    for f in sorted(F):
        for e in combinations(f,2): E[e].append(f)
    return E

def disk(k,n,seed):
    r=random.Random(seed)
    forced=(seed%3!=0)
    h=n-2 if forced else n
    b=r.randint(k if forced else k+1,h)
    B=list(range(b))
    p=B[:]
    if b<h and r.randrange(2):
        F={triangle(i,(i+1)%b,b) for i in B}
        z=b+1
    else:
        F=set()
        while len(p)>3:
            j=r.randrange(len(p))
            F.add(triangle(p[j-1],p[j],p[(j+1)%len(p)]))
            p.pop(j)
        F.add(triangle(*p))
        z=b
    for v in range(z,h):
        E=incidence(F)
        if r.randrange(2) and any(len(fs)==2 for fs in E.values()):
            e=r.choice(sorted(e for e,fs in E.items() if len(fs)==2))
            for f in E[e]:
                x=next(x for x in f if x not in e)
                F.remove(f)
                F.update(triangle(x,u,v) for u in e)
        else:
            f=r.choice(sorted(F)); F.remove(f)
            F.update(triangle(x,y,v) for x,y in combinations(f,2))
    for _ in range(r.randrange(3*n+1)):
        E=incidence(F)
        flips=[]
        for (u,v),fs in E.items():
            if len(fs)==2:
                x,y=[next(w for w in f if w!=u and w!=v) for f in fs]
                if edge(x,y) not in E: flips.append((u,v,x,y,fs))
        if not flips: break
        u,v,x,y,fs=r.choice(flips)
        F.difference_update(fs)
        F.update((triangle(x,y,u),triangle(x,y,v)))
    if forced:
        j=r.randrange(k-1,b)
        u,v=B[j],B[(j+1)%b]
        for z in (n-2,n-1):
            f,=incidence(F)[edge(u,v)]
            x=next(x for x in f if x not in (u,v))
            F.remove(f); F.update((triangle(u,z,x),triangle(z,v,x)))
            B.insert(B.index(u)+1,z); u=z
    E=incidence(F)
    deg=Counter(v for e in E for v in e)
    def score(p):
        q=p[k:]
        return (sum(deg[x]==deg[y]==3 for x,y in zip(q,q[1:])),
                sum(deg[x]==3 for x in q))
    opts=[B[i:]+B[:i] for i in range(len(B))]
    s=max(map(score,opts))
    B=r.choice([p for p in opts if score(p)==s])
    order=B+sorted(set(range(n))-set(B))
    ix={v:i for i,v in enumerate(order)}
    F=tuple(sorted(triangle(*(ix[v] for v in f)) for f in F))
    E=incidence(F)
    assert {e for e,fs in E.items() if len(fs)==1}=={edge((i-1)%len(B),i) for i in range(len(B))}
    assert n-len(E)+len(F)==1 and all(len(fs)<=2 for fs in E.values())
    return n,len(B),F

@lru_cache(None)
def words(k):
    if k==1: return ((0,),)
    return tuple(p+(c,) for p in words(k-1) for c in range(min(4,max(p)+2)))

@lru_cache(None)
def base(k):
    W=words(k)
    P=[[0]*4 for _ in range(k)]
    for i,w in enumerate(W):
        for j,c in enumerate(w): P[j][c]|=1<<i
    return (1<<len(W))-1,P

@lru_cache(None)
def table(k,p,t):
    full,P=base(k)
    tests=[]
    for s in combinations(range(4),t-1):
        a=0
        for v in p:
            for c in range(4):
                if c not in s: a|=P[v][c]
        tests.append((sum(1<<c for c in s),a))
    out=[full]*16
    for u in range(16):
        for s,a in tests:
            if not u&~s: out[u]&=a
    return np.array(out,dtype=object)

@lru_cache(None)
def used(n):
    if not n: return np.array(0,dtype=np.uint8)
    return used(n-1)[...,None] | np.array([1,2,4,8],dtype=np.uint8)

def eliminate(k,A):
    a=base(k)[0]
    for q,b in A:
        if not q: a &= b
    A=[(q,b) for q,b in A if q]
    while a and A:
        vs={v for q,b in A for v in q}
        x=min(vs,key=lambda v:(len({w for q,b in A if v in q for w in q}),v))
        bucket=[(q,b) for q,b in A if x in q]
        A=[(q,b) for q,b in A if x not in q]
        S=sorted({w for q,b in bucket for w in q})
        val=None
        for q,b in bucket:
            b=b.reshape(tuple(4 if v in q else 1 for v in S))
            val=b if val is None else val&b
        val=np.bitwise_or.reduce(val,axis=S.index(x))
        S.remove(x)
        if S: A.append((tuple(S),val))
        else: a &= int(val)
    return a

def shore(k,D):
    n,b,F=D
    E=incidence(F)
    N=[tuple(sorted(w for e in E if v in e for w in e if w!=v)) for v in range(n)]
    fm=[sum(1<<v for v in f) for f in F]
    @lru_cache(None)
    def factor(t,scope):
        q=tuple(v for v in scope if v>=k)
        L=table(k,tuple(v for v in scope if v<k),t)
        return q,L[used(len(q))] if q else int(L[0])
    # Saturating a marking without touching any formerly untouched off-seam
    # vertex only shrinks its word set and can only increase seam coverage.
    masks={sum(1<<i for i,f in enumerate(fm) if not f&(u<<k)) for u in range(1<<(n-k))}
    rows={}
    full=(1<<len(F))-1
    for m in sorted(masks,reverse=True):
        t=0; neq=set(); large=[]
        for i,f in enumerate(F):
            if m>>i&1:
                t|=fm[i]; neq.update(combinations(f,2))
        for v in range(k,n):
            if not t>>v&1:
                if len(N[v])<=3: neq.update(combinations(N[v],2))
                else: large.append(factor(3,N[v]))
        w=eliminate(k,large+[factor(2,e) for e in sorted(neq)])
        rows.setdefault((w,t% (1<<k)),m)
    R=[]
    for (w,t),m in sorted(rows.items(),key=lambda z:(z[0][0].bit_count(),-z[0][1].bit_count())):
        if not any((a&w)==a and (u&t)==t for a,u,_ in R): R.append((w,t,m))
    C=tuple(e for e in E if e[1]<k and e[1]>e[0]+1)
    adj3=any(len(N[i])==len(N[i+1])==3 for i in range(k,b-1))
    return D,C,R,len(masks),adj3

def permute(a,perm):
    out=0
    while a:
        x=a&-a; out|=perm[x.bit_length()-1]; a-=x
    return out

def audit(k,shores):
    W=words(k); ix={w:i for i,w in enumerate(W)}
    def canon(w):
        p={}; return tuple(p.setdefault(c,len(p)) for c in w)
    rp=[1<<ix[canon(w[::-1])] for w in W]; tp=[1<<(k-1-i) for i in range(k)]
    @lru_cache(None)
    def rev(w): return permute(w,rp)
    def groups(reverse):
        g={}
        for i,((n,b,F),C,R,_,_) in enumerate(shores):
            C=sum(1<<(x*k+y) for x,y in
                  (((k-1-y,k-1-x) for x,y in C) if reverse else C))
            for w,t,m in R:
                if reverse: w,t=rev(w),permute(t,tp)
                key=n,C,w,t,int(m!=(1<<len(F))-1)
                if key not in g: g[key]=[1,i,m]
                else: g[key][0]+=1
        return [(*key,*v) for key,v in g.items()]
    g=groups(False); whole=(1<<k)-1
    counts=[0]*3; ones=[0]*3; best=[None]*3
    for revflag,right in enumerate((g,groups(True))):
        for n,C,w,t,h,z,i,m in g:
            for N,A,b,u,H,Z,j,M in right:
                if n+N-k<=14 or C&A or t|u!=whole: continue
                q=h+H; s=(w&b).bit_count()
                counts[q]+=z*Z
                if s==1: ones[q]+=z*Z
                if best[q] is None or s<best[q][0]:
                    x=w&b
                    best[q]=(s,i,m,j,M,revflag,w.bit_count(),b.bit_count(),
                             W[(x&-x).bit_length()-1] if x else None)
                    if not s: return counts,ones,best,True
    return counts,ones,best,False

for k in (6,7,8):
    st=time.monotonic()
    shores=[shore(k,disk(k,10+j%5,810000*k+j)) for j in range(1500)]
    counts,ones,best,hit=audit(k,shores)
    print("k",k,"shores",len(shores),"with_adjacent_off_seam_3s",sum(s[4] for s in shores),
          "all_unsaturated_markings",sum(1<<len(s[0][2]) for s in shores),
          "saturated",sum(s[3] for s in shores),"frontier",sum(len(s[2]) for s in shores),
          "ordered_eligible_frontier_pairs_by_nonfull_count",counts,
          "singleton_intersections",ones,"minima",best,
          "seconds",round(time.monotonic()-st,2),flush=True)
    b=min((x for x in best if x is not None),key=lambda x:(x[0],x[1]))
    if hit:
        _,i,m,j,M,r,*_=b
        print("HIT: (order,boundary_length,lex_sorted_faces), seam=range(k), mark by face index",
              shores[i][0],m,shores[j][0],M,"reverse",r,flush=True)
        break
    if k==8 and best[2]:
        _,i,m,j,M,r,*_=best[2]
        print("tightest two-nonfull example:",shores[i][0],m,shores[j][0],M,"reverse",r)
```
