```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import networkx as nx

# All unlabeled disjointness quotients on <=7 bags. Unlike the preceding
# searches, no clique of proposed centers or distinguished P3 is prescribed.
# Up to TWO bags may be arbitrary linear forests on <=5 vertices each.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def parts(n,lo=1):
    if not n:
        yield ()
    for j in range(lo,n+1):
        for p in parts(n-j,j):
            yield (j,)+p

shapes=[p for n in range(1,6) for p in parts(n)]
def info(p):
    n=sum(p)
    w=1+int(max(p)>1)
    # Minimum clique number in an internal nonedge's common neighborhood.
    req=99 if p in [(1,),(2,)] else int(p==(3,))
    univ=any(l==n and l<=3 for l in p)
    return n,n-len(p),w,req,univ
S={p:info(p) for p in shapes}
ordinary=((1,),(2,))
special={w:[p for p in shapes if p not in ordinary and S[p][2]==w] for w in (1,2)}

def labels(B):
    h=len(B); full=(1<<h)-1
    F=[full ^ (1<<i) ^ B[i] for i in range(h)]
    cl=[m for m in range(1,full+1) if all(not (m&~(F[i]|1<<i)) for i in bits(m))]
    maxcl=[m for m in cl if all(m&~F[i] for i in bits(full^m))]
    @lru_cache(None)
    def order(rem,seen):
        if not rem:
            return ()
        future=0
        for j in bits(rem):
            future|=maxcl[j]
        active=seen&future
        for j in bits(rem):
            m=maxcl[j]
            if not active&~m:
                t=order(rem^(1<<j),seen|m)
                if t is not None:
                    return (m,)+t
        return None
    O=order((1<<len(maxcl))-1,0)
    I=None
    if O is not None:
        pos=[[k for k,m in enumerate(O) if m>>i&1] for i in range(h)]
        I=tuple((8*min(a)+i,8*max(a)+7) for i,a in enumerate(pos))
    edges=list(combinations(range(h),2))
    E=lambda m:sum(1<<j for j,(x,y) in enumerate(edges) if m>>x&1 and m>>y&1)
    blocks=[(m,E(m)) for m in cl if m.bit_count()>1]
    rem=0
    for m,e in blocks: rem|=e
    @lru_cache(None)
    def partition(r,one,two):
        if not r: return ()
        b=r&-r
        for m,e in blocks:
            if e&b and not e&~r and not m&two:
                tail=partition(r^e,one|m,two|(m&one))
                if tail is not None: return (m,)+tail
        return None
    cover=partition(rem,0,0)
    D=None
    if cover is not None:
        L=[[j for j,m in enumerate(cover) if m>>i&1] for i in range(h)]
        v=len(cover)
        for a in L:
            while len(a)<2:
                a.append(v); v+=1
        D=tuple(map(tuple,L))
    return I,D

@lru_cache(None)
def local(p,marks):
    comps=[]; off=0
    for l in p:
        comps.append(tuple(range(off,off+l))); off+=l
    out=[]
    for k in range(5):
        seq=[]; seen=set()
        for sel in combinations(range(off),k):
            u=sum(1<<v for v in sel); names=[]; other=[]
            for j,c in enumerate(comps):
                m=(u>>c[0])&((1<<len(c))-1)
                marked=[v for v in marks if v in c]
                if all(2*v==c[0]+c[-1] for v in marked):
                    rev=sum(1<<(len(c)-1-i) for i in bits(m))
                    m=min(m,rev)
                if marked: names.append((j,m))
                else: other.append((len(c),m))
            sig=(tuple(names),tuple(sorted(other)))
            if sig not in seen:
                seen.add(sig); seq.append(u)
        out.append(tuple(seq))
    return tuple(out)

def oracle(B,P,I,D,s):
    h=len(P); offsets=[]; bags=[]; starts=[]; A=[]; n=0
    for p in P:
        offsets.append(n); bags.append(((1<<sum(p))-1)<<n)
        t=0
        for l in p:
            for j in range(l):
                A.append(((1<<(n-1)) if j else 0) | ((1<<(n+1)) if j+1<l else 0))
                if j+1<l:t|=1<<n
                n+=1
        starts.append(t)
    for i in range(h):
        ext=sum(bags[j] for j in bits(B[i]))
        for v in bits(bags[i]): A[v]|=ext
    if I is not None:
        order=sorted(range(h),key=lambda j:I[j][1])
        pred=[sum(I[i][1]<I[j][0] for i in order) for j in order]
        def pack(w):
            dp=[0]
            for j,k in zip(order,pred): dp.append(max(dp[-1],w[j]+dp[k]))
            return dp[-1]
    else:
        matches=[]
        for m in range(1<<h):
            ends=[x for i in bits(m) for x in D[i]]
            if len(ends)==len(set(ends)):matches.append(m)
        M=[tuple(bits(m)) for m in matches if not any(t!=m and m&t==m for t in matches)]
        def pack(w):return max(sum(w[i] for i in a) for a in M)
    @lru_cache(None)
    def omega(W):
        return pack([int(bool(b&W))+int(bool(W&(W>>1)&t)) for b,t in zip(bags,starts)])
    pairs=[]
    for i,p in enumerate(P):
        for z in local(p,())[2]:
            a,b=(v+offsets[i] for v in bits(z))
            if not A[a]>>b&1:
                pairs.append((0 if A[a]&A[b]&bags[i] else 1,a,b))
        for j in range(i):
            if B[i]>>j&1: continue
            for x,y in product(local(P[j],())[1],local(p,())[1]):
                pairs.append((2,x.bit_length()-1+offsets[j],y.bit_length()-1+offsets[i]))
    def hit(e):
        G=A.copy()
        if e:
            x,y=e; G[x]|=1<<y; G[y]|=1<<x
        layers=[[0],[],[],[],[]]
        for i,p in enumerate(P):
            o=offsets[i]
            L=local(p,tuple(v-o for v in e if bags[i]>>v&1))
            for k in range(4,0,-1):
                layers[k].extend(a | b<<o for j in range(1,k+1)
                                 for a in layers[k-j] for b in L[j])
        for z in layers[4]:
            a,b,c,d=bits(z)
            W=G[a]&G[b]&G[c]&G[d]
            if W.bit_count()<s:continue
            deg=tuple((G[v]&z).bit_count() for v in (a,b,c,d))
            if sum(deg)<8 and sorted(deg)!=[1,1,2,2]:continue
            if omega(W)>=s or (e and W>>x&1 and W>>y&1 and
                              2+omega(W&A[x]&A[y])>=s):
                return True
        return False
    if hit(()):return "contains"
    repaired=False
    for kind,a,b in sorted(pairs):
        if not hit((a,b)):
            return ("closure failed" if kind==0 else
                    "repaired then failed" if repaired else "other failed")
        if kind==0:repaired=True
    return "saturated"

def run():
    counts=Counter(); profiles=Counter(); examples={}
    for Q in nx.graph_atlas_g():
        h=len(Q)
        if not h or not nx.is_connected(Q):continue
        B=tuple(sum(1<<j for j in Q[i]) for i in range(h)); full=(1<<h)-1
        universal=tuple(i for i in range(h) if B[i]|1<<i==full)
        # Work with reduced candidates: peel off universal vertices,
        # decreasing s by one each time. At s=3 equality is known.
        if len(universal)>2:continue
        I,D=labels(B)
        if I is None and D is None:continue
        counts["labelable quotients"]+=1
        joins=list(Q.edges())
        gaps=[B[i]&B[j] for i,j in combinations(range(h),2) if not B[i]>>j&1]
        GM=nx.algorithms.isomorphism.GraphMatcher(Q,Q)
        perms=[tuple(p[i] for i in range(h)) for p in GM.isomorphisms_iter()]
        seenW=set()
        for mask in range(1<<h):
            if mask in seenW:continue
            w=tuple(1+((mask>>i)&1) for i in range(h))
            for pi in perms: seenW.add(sum(1<<pi[i] for i in bits(mask)))
            om=[0]*(1<<h)
            for m in range(1,1<<h):
                b=m&-m; i=b.bit_length()-1
                om[m]=max(om[m^b],w[i]+om[m&B[i]])
            top=om[-1]; upper=min([top-1]+[om[m] for m in gaps])
            for s in range(max(4,top-3),upper+1):
                counts["weight profiles passing interbag clique test"]+=1
                done=set()
                for z in range(len(universal),3):
                    for roles in combinations(range(h),z):
                        if not set(universal)<=set(roles):continue
                        opts=[[p for p in special[w[i]] if S[p][3]+om[B[i]]>=s and
                               not (i in universal and S[p][4])] for i in roles]
                        for choice in product(*opts):
                            P=[ordinary[v-1] for v in w]
                            for i,p in zip(roles,choice):P[i]=p
                            P=tuple(P)
                            if P in done:continue
                            sizes=[S[p][0] for p in P]; n=sum(sizes)
                            m=n-s
                            if m<4:continue
                            E=sum(S[p][1] for p in P)+sum(sizes[i]*sizes[j] for i,j in joins)
                            rhs=s*(s-1)//2+s*m+m//2+2*(m%2)
                            if E>=rhs:continue
                            for pi in perms:done.add(tuple(P[i] for i in pi))
                            counts["strict representatives"]+=1
                            ans=oracle(B,P,I,D,s)
                            profiles[(h,ans)]+=1
                            if ans not in examples:
                                examples[ans]=(s,n,E,rhs,h,sorted(joins),P,I,D)
                            if ans=="saturated":
                                print("CANDIDATE",examples[ans],flush=True);return
    print("counts",dict(counts))
    print("outcomes by quotient order",sorted(profiles.items()))
    for a,v in examples.items():print("first",a,v)
run()
```
