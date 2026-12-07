```python
from itertools import combinations as cb, permutations, combinations_with_replacement as rep
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(s): return sum(1<<i for i in s)
def append(g,x): return [v|(((x>>i)&1)<<len(g)) for i,v in enumerate(g)]+[x]
E=list(cb(range(6),2))
g0=[(63^(1<<i))|(1<<(6+i)) for i in range(6)]+[(4032^(1<<(6+i)))|(1<<i) for i in range(6)]
# In lexicographic private-edge coordinates the unrestricted 12-vertex
# screen left exactly the cliques plus isolates for Q=K6.
W=[0,1,2,35,512,518,615,5632,5646,5871,32256,32286,32767]
for w in W:
    support=set(v for j in bits(w) for v in E[j])
    assert w.bit_count()==len(support)*(len(support)-1)//2
def contact(x): return x&63
def active(x):
    q=contact(x)
    return q.bit_count()==1 and ((x>>6)&(63^q))==(63^q)
def winning(x):
    q=contact(x)
    return q and (x&4032==4032 or active(x))
def must_link(x,y):
    return active(x) and contact(y)!=contact(x)
def private_ok(x):
    q=x&63
    if q.bit_count()!=1: return True
    v=(x>>6)&(63^q)
    return v==0 or v==63^q

one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in (0,1)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    ed={tuple(sorted(t)) for t in zip(p,p[1:])}
    for k in (4,5):
        h=mask(i for i,e in enumerate(cb(range(k),2)) if e in ed)
        x=mask(i for i in range(k) if (i,k) in ed)
        if k==5: one[h].add(x)
        else: two[int((4,5) in ed)][h][x].add(mask(i for i in range(k) if (i,5) in ed))
def patterns(g,k,last=False):
    n=len(g)
    it=(t+(n-1,) for t in cb(range(n-1),k-1)) if last else cb(range(n),k)
    for t in it:
        h=mask(i for i,(u,v) in enumerate(cb(t,2)) if g[u]>>v&1)
        yield h,t
def columns(n,L):
    return [mask(j for j,x in enumerate(L) if x>>v&1) for v in range(n)]
def partition(t,cols,full):
    out=[full]
    for v in t:
        c=cols[v]
        out=[s&~c for s in out]+[s&c for s in out]
    return out
def relations(g,L,P=None):
    m=len(L); full=(1<<m)-1; cols=columns(len(g),L)
    A=[full]*m; B=[full]*m
    if P:
        PL,PA,PB=P
        lookup={x:j for j,x in enumerate(PL)}; lim=(1<<(len(g)-1))-1
        ids=[lookup[x&lim] for x in L]
        # Compress arbitrary parent subsets into child index coordinates.
        @lru_cache(None)
        def lift(s): return mask(i for i,j in enumerate(ids) if s>>j&1)
        A=[lift(PA[j]) for j in ids]; B=[lift(PB[j]) for j in ids]
    for h,t in patterns(g,4,P is not None):
        if h not in two[0] and h not in two[1]: continue
        blocks=partition(t,cols,full)
        for rel,tab in ((A,two[1]),(B,two[0])):
            for x,ys in tab.get(h,{}).items():
                forbid=sum(blocks[y] for y in ys)
                if forbid:
                    f=~forbid
                    for j in bits(blocks[x]): rel[j]&=f
    if P is None:
        for j,x in enumerate(L):
            if contact(x).bit_count()!=1: continue
            for k,y in enumerate(L):
                if contact(y).bit_count()!=1 or contact(x)==contact(y): continue
                # Substitute both private vertices. For two cold vertices,
                # the four remaining p's form K4 so the pair cannot be an
                # isolated K2; for hot/cold their adjacency must also be zero.
                # For two hot vertices the substituted six must form a clique.
                if active(x) and active(y): B[j]&=~(1<<k)
                else: A[j]&=~(1<<k)
    return cols,A,B
def base():
    L=[x for x in range(4096) if x&63 and private_ok(x)]
    cs=columns(12,L); full=(1<<len(L))-1; z=full
    for h,t in patterns(g0,5):
        if h not in one: continue
        block=partition(t,cs,full)
        for y in one[h]: z&=~block[y]
    L=[L[j] for j in bits(z)]
    return g0,L,*relations(g0,L)

def comps(g,s):
    rem=s
    while rem:
        todo=rem&-rem; h=0
        while todo:
            h|=todo; nbr=0
            for i in bits(todo): nbr|=s&~g[i]
            todo=nbr&~h
        yield h
        rem&=~h
def filters(g,L,co,A,B):
    n=len(g); allv=(1<<n)-1; full=(1<<len(L))-1; fixed=[]; extra=[]
    @lru_cache(None)
    def missing(s):
        v=full
        for j in bits(s): v&=~co[j]
        return v
    @lru_cache(None)
    def sees(s):
        v=full
        for j in bits(s): v&=co[j]
        return v
    for k in range(1,6):
        for t in cb(range(n),k):
            s=mask(t); cover=s
            for j in t: cover|=g[j]
            gap=allv^cover
            if k==5 and gap: continue
            cc=list(comps(g,s))
            if not gap and (k<=3 or len(cc)>1): fixed.append((t,missing(s)))
            if k==5: continue
            trig=sees(gap)
            if k>=3 and trig:
                v=0
                for c in cc: v|=sees(c)
                trig &=v
            if trig: extra.append((trig,missing(s)))
    z=full; both=[x|y for x,y in zip(A,B)]
    while True:
        old=z
        for t,S in fixed:
            S &=z
            if not S: return 0,('set',t),None
            for j in bits(z):
                if not both[j]&S: z^=1<<j
        for trig,S in extra:
            S &=z
            for j in bits(z&trig):
                if not B[j]&S: z^=1<<j
        if old==z: break
    return z,None,[( (S&z).bit_count(),2,t,-1,S&z) for t,S in fixed if len(t)>3]
Qpos=lambda c: len(c)==3 and len(set(c))==3 and max(c)<6
def newnode(data,x,known):
    g,L,co,A,B,z=data
    n=len(g); j=L.index(x); h=append(g,x)
    LL=[L[k] for k in bits(B[j]&z)]+[L[k]|(1<<n) for k in bits(A[j]&z)]
    # All private transversals which are cliques are maximum. With an
    # active private substituted, a winning Q-triple robber of another
    # label (or a multi-contact) still has to see that private.
    LL=[y for y in LL if all(not Qpos(c) or not must_link(y,h[v]) or y>>v&1 for c,v in known)]
    return h,LL,*relations(h,LL,(L,A,B))
@lru_cache(None)
def ops(n):
    C=list(rep(range(n),3)); I={t:i for i,t in enumerate(C)}
    pairs=list(rep(range(n),2)); J={t:j for j,t in enumerate(pairs)}
    return C,I,pairs,J
def game(data,known,opts):
    g,L,co,A,B,z=data; n=len(g); old=(1<<n)-1
    near=[x|1<<j for j,x in enumerate(g)]
    rows=[x|((z&co[j])<<n) for j,x in enumerate(near)]+[x|((z&a)<<n) for x,a in zip(L,A)]
    C,I,ab,J=ops(n); nb=[list(bits(x)) for x in near]
    typ=[x&4095 for x in near]
    goodold=mask(j for j in range(6,n) if winning(typ[j]) and
                 all(not must_link(typ[u],typ[j]) or near[j]>>u&1 for u in range(6,n)))
    good=mask(j for j in bits(z) if winning(L[j]) and
              all(not must_link(typ[u],L[j]) or L[j]>>u&1 for u in range(6,n)))
    T=[]
    for c in C:
        i,j,k=c; y=old&~(near[i]|near[j]|near[k]); v=z&~(co[i]|co[j]|co[k])
        if Qpos(c): y&=goodold; v&=good
        T.append(y|(v<<n))
    u1=[[I[tuple(sorted((v,j,k)))] for v in nb[i]] for i in range(n) for j,k in ab]
    u2=[[i*len(ab)+J[tuple(sorted((v,k)))] for v in nb[j]] for i,j in ab for k in range(n)]
    u3=[[J[i,j]*n+v for v in nb[k]] for i,j,k in C]
    @lru_cache(None)
    def N(s):
        y=0
        for j in bits(s): y|=rows[j]
        return y
    def reduce(X,ops):
        Y=[]
        for op in ops:
            v=X[op[0]]
            for j in op[1:]:
                v&=X[j]
                if not v: break
            Y.append(v)
        return Y
    dep=0
    while True:
        if 0 in T: return ('empty',C[T.index(0)],dep),None
        for c,r in known:
            if not T[I[c]]>>r&1: return ('out',c,r,dep),None
        Y=reduce(reduce(reduce([N(x) for x in T],u1),u2),u3)
        Y=[x&y for x,y in zip(T,Y)]
        if Y==T: break
        T=Y; dep+=1
    for j,t in enumerate(T):
        if not t&old: opts.append((t.bit_count(),1,C[j],-1,t>>n))
    for c,r in known:
        for j in {I[tuple(sorted(p))] for p in __import__('itertools').product(*(nb[u] for u in c))}:
            t=T[j]&rows[r]
            if not t&old: opts.append((t.bit_count(),0,C[j],r,t>>n))
    if not opts: return ('no-obligation',dep),None
    k,how,c,r,t=min(opts)
    return ('branch',k,how,c,r,dep),(None if how==2 else c,[L[j] for j in bits(t)])

def analyze(raw,known):
    z,err,op=filters(*raw)
    if err: return None,err,None
    data=(*raw,z)
    why,branch=game(data,known,op)
    return data,why,branch
start=monotonic()
p,why,br=analyze(base(),[])
print("base",why,None if br is None else br[1][:60],flush=True)
counts=Counter(); frontier=[]
def descend(parent,x,c,known,path,maxdepth):
    nk=known+([(c,len(parent[0]))] if c is not None else [])
    data,why,br=analyze(newnode(parent,x,nk),nk)
    counts[why[0]]+=1; path=path+[x]
    if len(path)<=2:
        print("node",path,why,None if not br else br[1][:40],flush=True)
    if br:
        C,S=br
        if len(path)>=maxdepth or len(S)>16 or monotonic()-start>215:
            frontier.append((path,why,S[:12]))
        else:
            for y in S:
                if monotonic()-start>248:
                    frontier.append((path,('unprocessed',len(S)),S)); break
                descend(data,y,C,nk,path,maxdepth)
for r in (2016,4040,4056,4088):
    if monotonic()-start>245: print("unprocessed root",r); continue
    descend(p,r,(0,1,2),[],[],3)
print("node outcomes",dict(counts),"frontier count",len(frontier),"first frontier",frontier[:22])
print("seconds",round(monotonic()-start,1))
```
