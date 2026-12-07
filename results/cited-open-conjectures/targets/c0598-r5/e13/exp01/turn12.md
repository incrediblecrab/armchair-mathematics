```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

# Audit the zero-private-edge leaves twice on the same type space.
# A nonempty result without the minimum-order test is not a counterexample.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def mask(t): return sum(1<<i for i in t)
def append(g,x): return [v|(((x>>i)&1)<<len(g)) for i,v in enumerate(g)]+[x]
def seed(a):
    return [((63^(1<<i)) & (~(1<<(1-i)) if not a and i<2 else -1))|(1<<(6+i))
            for i in range(6)]+[1<<i for i in range(6)]
def allowed_contacts(a,c):
    if len(set(c))!=3 or max(c)>=6: return None
    s=mask(c); rem=63^s
    if not a:
        if not s&3: return None
        if (s&3).bit_count()==1: return {rem&60}
    return {v for v in range(64) if v&~rem==0 and v.bit_count()>=2}

one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in (0,1)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    ed={tuple(sorted(t)) for t in zip(p,p[1:])}
    for k in (4,5):
        h=mask(i for i,e in enumerate(combinations(range(k),2)) if e in ed)
        x=mask(i for i in range(k) if (i,k) in ed)
        if k==5: one[h].add(x)
        else: two[int((4,5) in ed)][h][x].add(mask(i for i in range(4) if (i,5) in ed))
def patterns(g,k):
    for t in combinations(range(len(g)),k):
        yield t,mask(i for i,(u,v) in enumerate(combinations(t,2)) if g[u]>>v&1)
def cols(n,L): return [mask(j for j,x in enumerate(L) if x>>v&1) for v in range(n)]
def partition(t,co,F):
    R=[F]
    for u in t: R=[r&~co[u] for r in R]+[r&co[u] for r in R]
    return R
def build(g):
    n=len(g)
    L=[x for x in range(1<<n) if x&63 and ((x&63).bit_count()>1 or
       ((x>>6)&~(x&63))==0)]
    # All private vertices miss both stipulated multi-contact winners and
    # other labels' private witnesses. No assumption about their own p_i.
    F=(1<<len(L))-1; co=cols(n,L); z=F
    for t,h in patterns(g,5):
        if h not in one: continue
        R=partition(t,co,F)
        for u in one[h]: z&=~R[u]
    L=[L[j] for j in bits(z)]
    F=(1<<len(L))-1; co=cols(n,L); A=[F]*len(L); B=A.copy()
    for t,h in patterns(g,4):
        R=partition(t,co,F)
        for tab,rel in zip(two,(B,A)):
            for x,Y in tab.get(h,{}).items():
                forbid=sum(R[y] for y in Y)
                if forbid:
                    f=~forbid
                    for j in bits(R[x]): rel[j]&=f
    P=[mask(j for j,x in enumerate(L) if x&63==1<<i) for i in range(6)]
    for i,p in enumerate(P):
        f=~(sum(P)^p)
        for j in bits(p): A[j]&=f
    assert all(v>>j&1 for j,v in enumerate(A))
    return L,co,A,B

def minimum(g,L,co,A,B):
    n=len(g); allv=(1<<n)-1; F=(1<<len(L))-1
    @lru_cache(None)
    def conj(s,positive):
        z=F
        for j in bits(s): z&=co[j] if positive else ~co[j]
        return z
    fixed=[]; implied=[]
    for k in range(1,6):
        for t in combinations(range(n),k):
            s=mask(t); cover=s
            for j in t: cover|=g[j]
            gap=allv^cover
            if k==5 and gap: continue
            comps=[]; rem=s
            while rem:
                v=rem&-rem
                while True:
                    u=v
                    for j in bits(u): v|=rem&~g[j]
                    if v==u: break
                comps.append(v); rem^=v
            W=conj(s,False)
            if not gap and (k<=3 or len(comps)>1): fixed.append((t,W))
            if k<5:
                trig=conj(gap,True)
                if k>=3:
                    b=0
                    for c in comps: b|=conj(c,True)
                    trig&=b
                if trig: implied.append((t,trig,W))
    z=F; both=[a|b for a,b in zip(A,B)]; hist=[z.bit_count()]
    while True:
        prev=z
        for t,W in fixed:
            W &=z
            if not W: return 0,hist,('dominating set',t)
            for j in bits(z&~W):
                if not both[j]&W: z^=1<<j
        for t,trig,W in implied:
            W &=z
            for j in bits(z&trig):
                if not B[j]&W: z^=1<<j
        if z==prev: return z,hist,None
        hist.append(z.bit_count())

def check(g,L,co,A,z,a,r,y):
    n=len(g); allv=(1<<n)-1
    C=list(combinations_with_replacement(range(n),3)); I={t:j for j,t in enumerate(C)}
    near=[v|1<<j for j,v in enumerate(g)]
    rows=[v|((z&co[j])<<n) for j,v in enumerate(near)]+[x|((z&A[j])<<n) for j,x in enumerate(L)]
    T=[]
    for c in C:
        u,v,w=c
        named=allv&~(near[u]|near[v]|near[w]); new=z&~(co[u]|co[v]|co[w])
        Q=allowed_contacts(a,c)
        if Q is not None:
            named=mask(j for j in bits(named) if j>=12 and g[j]&63 in Q and not g[j]&4032)
            new=mask(j for j in bits(new) if L[j]&63 in Q and not L[j]&4032)
        T.append(named|(new<<n))
    nb=[list(bits(x)) for x in near]
    nxt=[sorted({I[tuple(sorted(p))] for p in product(*(nb[j] for j in c))},
                key=lambda d:(T[d].bit_count(),C[d])) for c in C]
    @lru_cache(None)
    def close(t):
        v=0
        for j in bits(t): v|=rows[j]
        return v
    def label(j): return ('v',j) if j<n else ('mask',L[j-n])
    dep=0; first=None
    while True:
        if 0 in T: return ('empty',C[T.index(0)],dep),first
        if not T[I[0,1,2]]>>12&1: return ('root lost',(0,1,2),12,dep),first
        d0=(0,1,3) if a else (0,2,3)
        if not T[I[d0]]>>13&1: return ('reply lost',d0,13,dep),first
        reach=[close(t) for t in T]; Y=[]
        for j,s in enumerate(T):
            for d in nxt[j]:
                s &=reach[d]
                if not s: break
            Y.append(s)
        if Y==T: return ('abstract fixed',dep),first
        if dep==0 and 0 in Y:
            j=min((j for j,s in enumerate(Y) if not s),key=lambda j:(T[j].bit_count(),C[j]))
            first=(C[j],[(label(u),C[next(d for d in nxt[j] if not rows[u]&T[d])]) for u in bits(T[j])])
        T=Y; dep+=1

start=monotonic(); counts=Counter()
for a in (0,1):
    for r in (24,56):
        for y in ((4144,) if not a else (4116,4132,4144,4148)):
            g=append(append(seed(a),r),y); L,co,A,B=build(g)
            z,h,err=minimum(g,L,co,A,B)
            why,proof=check(g,L,co,A,(1<<len(L))-1,a,r,y)
            why2,proof2=(err,None) if err else check(g,L,co,A,z,a,r,y)
            counts[why[0],why2[0]]+=1
            print("a,r,y",a,r,y,"without minimum",why,"minimum domain sizes",h,
                  "with minimum",why2,"T1 certificate",
                  None if proof2 is None else (proof2[0],len(proof2[1]),proof2[1][:8]),flush=True)
print("cross-check",dict(counts),"seconds",round(monotonic()-start,1))
```
