```python
from itertools import combinations as cb, combinations_with_replacement as rep, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

# Independent replay of the clique/clique leaf. Branch on failure of a
# smaller dominating biclique BEFORE choosing the robber's opening.
def bits(s):
    while s:
        v=s&-s
        yield v.bit_length()-1
        s-=v
def mask(t): return sum(1<<i for i in t)
def append(g,x):
    return tuple(v|(((x>>i)&1)<<len(g)) for i,v in enumerate(g))+(x,)
g0=tuple((63^(1<<i))|(1<<(6+i)) for i in range(6))+tuple((4032^(1<<(6+i)))|(1<<i) for i in range(6))
def hot(x):
    q=x&63
    return q.bit_count()==1 and ((x>>6)&(63^q))==63^q
def forced(x,y): return hot(x) and x&63!=y&63
def win(x): return (x&4032)==4032 or hot(x)
def qpos(c): return len(c)==3 and len(set(c))==3 and max(c)<6

# Construct all forbidden patterns by testing degrees AND connectivity on
# all 32768 labelled six-vertex graphs, independently of path generation.
E=list(cb(range(6),2)); E5=list(cb(range(5),2)); E4=list(cb(range(4),2))
bad1=defaultdict(set); bad2=[defaultdict(lambda:defaultdict(set)) for _ in (0,1)]
nh=0
for e in cb(range(15),5):
    g=[0]*6
    for h in e:
        i,j=E[h]; g[i]|=1<<j; g[j]|=1<<i
    if sorted(x.bit_count() for x in g)!=[1,1,2,2,2,2]: continue
    reach=1
    for _ in range(5):
        for j in bits(reach): reach|=g[j]
    if reach!=63: continue
    nh+=1
    for k,edges in ((4,E4),(5,E5)):
        h=mask(i for i,(u,v) in enumerate(edges) if g[u]>>v&1)
        x=g[k]&((1<<k)-1)
        if k==5: bad1[h].add(x)
        else: bad2[g[4]>>5][h][x].add(g[5]&15)
assert nh==360

def patterns(g,k,last):
    n=len(g)
    it=(t+(n-1,) for t in cb(range(n-1),k-1)) if last else cb(range(n),k)
    for t in it:
        yield t,mask(i for i,(u,v) in enumerate(cb(t,2)) if g[u]>>v&1)
def cols(n,L): return [mask(j for j,x in enumerate(L) if x>>v&1) for v in range(n)]
def partition(s,co,F):
    R=[F]
    for u in s:
        col=co[u]
        R=[r&~col for r in R]+[r&col for r in R]
    return R
def base_types():
    L=[]
    for x in range(1,4096):
        q=x&63
        if not q: continue
        if q.bit_count()==1 and ((x>>6)&~q) not in (0,63^q): continue
        L.append(x)
    cs=cols(12,L); F=(1<<len(L))-1; z=F
    for t,h in patterns(g0,5,False):
        if h not in bad1: continue
        R=partition(t,cs,F)
        for x in bad1[h]: z&=~R[x]
    return [L[j] for j in bits(z)]
def relations(g,L,parent):
    n=len(g); F=(1<<len(L))-1; cs=cols(n,L)
    if parent is None:
        A=[F]*len(L); B=A.copy()
        for j,x in enumerate(L):
            if (x&63).bit_count()!=1: continue
            for k,y in enumerate(L):
                if (y&63).bit_count()!=1 or (x&63)==(y&63): continue
                rel=B if hot(x) and hot(y) else A
                rel[j]&=~(1<<k)
    else:
        _,old,_,P,Q,_=parent
        index={x:j for j,x in enumerate(old)}; ids=[index[x&((1<<(n-1))-1)] for x in L]
        @lru_cache(None)
        def lift(s): return mask(i for i,j in enumerate(ids) if s>>j&1)
        A=[lift(P[j]) for j in ids]; B=[lift(Q[j]) for j in ids]
    for t,h in patterns(g,4,parent is not None):
        if h not in bad2[1] and h not in bad2[0]: continue
        R=partition(t,cs,F)
        for tab,rel in zip(bad2,(B,A)):
            for x,Y in tab.get(h,{}).items():
                forbid=sum(R[y] for y in Y)
                if forbid:
                    f=~forbid
                    for j in bits(R[x]): rel[j]&=f
    return cs,A,B

def complement_components(g,s):
    rem=s
    while rem:
        S=rem&-rem
        while True:
            old=S
            for u in bits(S): S|=rem&~g[u]
            if S==old: break
        yield S; rem^=S
def domcheck(g,L,co,A,B):
    n=len(g); allv=(1<<n)-1; F=(1<<len(L))-1; required=[]; implied=[]
    @lru_cache(None)
    def common(s,positive):
        x=F
        for u in bits(s): x&=co[u] if positive else ~co[u]
        return x
    for k in range(1,6):
        for t in cb(range(n),k):
            s=mask(t); cover=s
            for u in t: cover|=g[u]
            gap=allv^cover
            if k==5 and gap: continue
            cc=list(complement_components(g,s))
            if not gap and (k<=3 or len(cc)>1):
                required.append((t,common(s,False)))
            if k<=4:
                trig=common(gap,True)
                if trig and k>=3:
                    b=0
                    for c in cc: b|=common(c,True)
                    trig&=b
                if trig: implied.append((trig,common(s,False)))
    z=F; both=[x|y for x,y in zip(A,B)]
    while True:
        prev=z
        for t,W in required:
            W&=z
            if not W: return z,('forced-domination',t),None
            for j in bits(z&~W):
                if not both[j]&W: z^=1<<j
        for trig,W in implied:
            W&=z
            for j in bits(z&trig):
                if not B[j]&W: z^=1<<j
        if z==prev: break
    return z,None,[( (W&z).bit_count(),2,t,-1,W&z) for t,W in required if len(t)>3]

@lru_cache(None)
def positions(n):
    C=list(rep(range(n),3)); return C,{c:j for j,c in enumerate(C)}
def game(data,K,opts):
    g,L,co,A,B,z=data; n=len(g); allv=(1<<n)-1
    N=[x|1<<u for u,x in enumerate(g)]
    rows=[x|((z&co[u])<<n) for u,x in enumerate(N)]+[x|(((A[j]|(1<<j))&z)<<n) for j,x in enumerate(L)]
    def valid(x,neighbors):
        return win(x) and all(not forced(N[u],x) or neighbors>>u&1 for u in range(6,n))
    gold=mask(u for u in range(6,n) if valid(N[u],N[u]))
    gnew=mask(j for j in bits(z) if valid(L[j],L[j]))
    C,I=positions(n)
    T=[]
    for c in C:
        u,v,w=c; y=allv&~(N[u]|N[v]|N[w]); t=z&~(co[u]|co[v]|co[w])
        if qpos(c): y&=gold; t&=gnew
        T.append(y|(t<<n))
    nb=[list(bits(x)) for x in N]
    nxt=[tuple(sorted({I[tuple(sorted(p))] for p in product(*(nb[u] for u in c))},
                      key=lambda d:T[d].bit_count())) for c in C]
    @lru_cache(None)
    def closure(x):
        y=0
        for u in bits(x): y|=rows[u]
        return y
    depth=0
    while True:
        if 0 in T: return ('empty-opening',C[T.index(0)],depth),None
        for c,r in K:
            if not T[I[c]]>>r&1: return ('lost-root',c,r,depth),None
        R=[closure(t) for t in T]; Y=[]
        for j,s in enumerate(T):
            for d in nxt[j]:
                s&=R[d]
                if not s: break
            Y.append(s)
        if Y==T: break
        T=Y; depth+=1
    for d,t in enumerate(T):
        if not t&allv: opts.append((t.bit_count(),1,C[d],-1,t>>n))
    for c,r in K:
        for d in nxt[I[c]]:
            t=T[d]&rows[r]
            if not t&allv: opts.append((t.bit_count(),0,C[d],r,t>>n))
    if not opts: return ('unresolved',depth),None
    k,how,t,r,S=min(opts)
    return ('branch',how,t,r,depth),(t if how<2 else None,[L[j] for j in bits(S)])
def analyze(g,L,parent,K):
    co,A,B=relations(g,L,parent)
    z,err,opts=domcheck(g,L,co,A,B)
    data=g,L,co,A,B,z
    if err: return data,err,None
    why,branch=game(data,K,opts)
    return data,why,branch
def child(parent,x,K):
    g,L,co,A,B,z=parent; n=len(g); j=L.index(x)
    h=append(g,x)
    LL=[L[k] for k in bits(B[j]&z)]+[(1<<n)|L[k] for k in bits(A[j]&z)]
    LL=[y for y in LL if all(not qpos(c) or not forced(y,h[u]) or y>>u&1 for c,u in K)]
    return analyze(h,LL,parent,K)

start=monotonic()
p,why,br=analyze(g0,base_types(),None,[])
print("base",why,br,flush=True)
assert why[1:3]==(2,(0,1,2,3,6))
assert sorted(br[1])==[16,32,48,176,304,560,4016]
# S_3 on q1,q2,q3 and S_2 on q4,q5 fix the entire obligation.
perms=[p+tuple(6+j for j in p) for p in permutations(range(6)) if p[0]==0 and set(p[1:4])=={1,2,3}]
def image(x,p): return mask(p[u] for u in bits(x))
reps=sorted({min(image(x,p) for p in perms) for x in br[1]})
assert reps==[16,48,176,4016]
nodes=Counter(); frontier=[]
def visit(parent,x,K,path):
    if monotonic()-start>248:
        frontier.append((path+[x],'time')); return
    data,why,br=child(parent,x,K); path=path+[x]; nodes[why[0]]+=1
    print("masks",path,"certificate",why,"options",None if br is None else br[1][:32],flush=True)
    if br:
        c,S=br
        if len(path)>=4 or len(S)>16:
            frontier.append((path,why,S)); return
        nxt=K+([(c,len(data[0]))] if c is not None else [])
        for y in S: visit(data,y,nxt,path)
    elif why[0]=='unresolved': frontier.append((path,why))
for x in reps: visit(p,x,[],[])
print("clique/clique witness-first replay",dict(nodes),"frontier",frontier,"seconds",round(monotonic()-start,1))
```
