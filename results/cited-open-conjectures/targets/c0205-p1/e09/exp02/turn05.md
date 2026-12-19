```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from time import monotonic
import networkx as nx

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def sub(x):
    y = x
    while y:
        yield y
        y = (y-1)&x

def tr(a, n):
    t = [0]*n
    for i,v in enumerate(a):
        for j in bits(v):
            t[j] |= 1<<i
    return tuple(t)

def unions(a):
    t = [0]*(1<<len(a))
    for x in range(1,len(t)):
        b = x & -x
        t[x] = t[x^b] | a[b.bit_length()-1]
    return t

def hall(a,k):
    n = len(a)
    return all(not 1<=x.bit_count()<=n-k or y.bit_count()>=x.bit_count()+k
               for x,y in enumerate(unions(a)))

def mate(a):
    owner = [-1]*len(a)
    def aug(i,seen):
        for j in bits(a[i]):
            if j not in seen:
                seen.add(j)
                if owner[j]<0 or aug(owner[j],seen):
                    owner[j] = i
                    return True
        return False
    for i in range(len(a)):
        aug(i,set())
    return owner

def augment(g):
    m=len(g); n=m+1; full=(1<<m)-1
    t=tr(g,m)
    def choices(a):
        tight=[u for u,v in enumerate(unions(a)) if 1<=u.bit_count()<=m-2
               and v.bit_count()==u.bit_count()+2]
        return [s for s in range(1<<m) if s.bit_count()>=4 and all(s&u for u in tight)]
    def build(s,w):
        return tuple(v|((s>>i&1)<<m) for i,v in enumerate(g))+(w,)
    good={(s,w) for s,w in product(choices(g),choices(t)) if hall(build(s,w),3)}
    st=Counter()
    for s,w in sorted(good):
        si=[i for i in bits(s) if (s^(1<<i),w) in good]
        wj=[j for j in bits(w) if (s,w^(1<<j)) in good]
        if len(si)>1 or len(wj)>1:
            st["conflicting forced spokes"]+=1
            continue
        a=build(s,w)
        c=tr(a,n)
        opts=[sum(1<<j for j in bits(v) if max(v.bit_count(),c[j].bit_count())>4)
              for v in a]
        if si: opts[si[0]] &= 1<<m
        if wj: opts[m] &= 1<<wj[0]
        M=mate(opts)
        if -1 in M:
            st["no allowed perfect matching"]+=1
            continue
        D=tuple(sum(1<<M[j] for j in bits(row) if M[j]!=i) for i,row in enumerate(a))
        DD=tr(D,n)
        deg=[(DD[i].bit_count(),D[i].bit_count()) for i in range(n)]
        assert (3,3) not in deg and all(v&(1<<i)==0 for i,v in enumerate(D))
        def reach(i,V,rows):
            x=1<<i
            while True:
                y=x
                for j in bits(x): y |= rows[j]&V
                if x==y: return x
                x=y
        cert={}
        cnt=0
        for z in range(3):
            for S in combinations(range(n),z):
                V=((1<<n)-1)^sum(1<<i for i in S)
                assert all(reach(i,V,D)==V for i in bits(V))
                cnt+=1
                if z!=2: continue
                for i in bits(V):
                    for j in bits(D[i]&V):
                        if (i,j) in cert: continue
                        d=list(D); d[i]^=1<<j
                        R=reach(i,V,d)
                        if R>>j&1: continue
                        assert [(u,v) for u in bits(R) for v in bits(D[u]&V&~R)]==[(i,j)]
                        cert[i,j]=(S,R)
        assert len(cert)==sum(v.bit_count() for v in D)
        print("COUNTEREXAMPLE",g,s,w,M,D,deg,cnt,sorted(cert.items()),flush=True)
        return
    print("augmentation",g,"surplus-three",len(good),dict(st),flush=True)

deadline=monotonic()+272
class Budget(Exception): pass
def tick():
    if monotonic()>deadline: raise Budget()

def heavy(m,r,s,hmin):
    out=defaultdict(list); seen=set()
    n=r+s
    for G in nx.nonisomorphic_trees(n):
        tick()
        a,b=nx.bipartite.sets(G)
        for I,J in ((a,b),(b,a)):
            if len(I)!=r: continue
            I=sorted(I); J=sorted(J)
            edges=[(i,r+j) for i in range(r) for j in range(s) if G.has_edge(I[i],J[j])]
            for h in range(hmin,n):
                for E in combinations(edges,h):
                    nb=[[] for _ in range(n)]
                    for i,j in E:
                        nb[i].append(j); nb[j].append(i)
                    if any(len(v)>m-(s if i<r else r)+1 for i,v in enumerate(nb)): continue
                    rem=set(range(n)); codes=[]
                    def tree(i,p):
                        return ("a" if i<r else "b")+"("+''.join(sorted(tree(j,i) for j in nb[i] if j!=p))+")"
                    while rem:
                        i=next(iter(rem)); comp={i}; stack=[i]
                        while stack:
                            for j in nb[stack.pop()]:
                                if j not in comp: comp.add(j); stack.append(j)
                        rem-=comp
                        codes.append(min(tree(i,-1) for i in comp))
                    key=tuple(sorted(codes))
                    if key in seen: continue
                    seen.add(key)
                    L=sorted(range(r),key=lambda i:-len(nb[i]))
                    K=sorted(range(r,n),key=lambda i:-len(nb[i]))
                    out[h].append(tuple(sum(1<<j for j,v in enumerate(K) if v in nb[i]) for i in L))
    return out

@lru_cache(None)
def Qs(a,b,q):
    if not q: return ((0,)*a,)
    found=set()
    for prev in Qs(a,b,q-1):
        for i in range(a):
            if prev[i].bit_count()==3 or i and prev[i]==prev[i-1]: continue
            for j in range(b):
                if prev[i]>>j&1: continue
                v=list(prev); v[i]|=1<<j
                c=tr(v,b)
                if max(x.bit_count() for x in c)>3: continue
                groups=[list(set(permutations(cj))) for d in (3,2,1)
                        if (cj:=[x for x in c if x.bit_count()==d])]
                form=min(tuple(sorted(tr(sum((tuple(t) for t in p),()),a),reverse=True))
                         for p in product(*groups))
                found.add(form)
    return tuple(sorted(found))

# Index all completions of one mixed block, with arbitrary labels on the
# high side and with permutations of identical Q rows factored out.
class Block:
    def __init__(self,Q,ds):
        a,b=len(Q),len(ds)
        lo=[max(0,4-d) for d in ds]
        hi=[max(0,a-d) for d in ds]
        self.rows=[]
        self.abs={}
        self.cache={}
        if any(x>y for x,y in zip(lo,hi)): return
        masks=[[v for v in range(1<<b) if v.bit_count()==3-q.bit_count()] for q in Q]
        qn=unions(Q)
        prior=[max((j for j in range(i) if Q[j]==Q[i]),default=-1) for i in range(a)]
        cols=[0]*b; rows=[]
        def rec(i):
            if i==a:
                for u,v in enumerate(unions(rows)):
                    if u and (v.bit_count()+1<u.bit_count() or
                              v.bit_count()+qn[u].bit_count()<u.bit_count()+2): return
                self.rows.append(tuple(rows))
                return
            need=sum(1<<j for j in range(b) if lo[j]-cols[j]==a-i)
            can=sum(1<<j for j in range(b) if cols[j]<hi[j])
            lower=rows[prior[i]] if prior[i]>=0 else 0
            for v in masks[i]:
                if v<lower or v&~can or need&~v: continue
                js=tuple(bits(v))
                for j in js: cols[j]+=1
                rows.append(v); rec(i+1); rows.pop()
                for j in js: cols[j]-=1
        rec(0)
        if not self.rows: return
        self.all=(1<<len(self.rows))-1
        size=(len(self.rows)+7)//8
        arr=[[bytearray(size) for j in range(b)] for i in range(a)]
        for t,rr in enumerate(self.rows):
            for i,v in enumerate(rr):
                for j in bits(v): arr[i][j][t>>3] |= 1<<(t&7)
        self.abs={(1<<i,1<<j):self.all^int.from_bytes(arr[i][j],"little")
                  for i in range(a) for j in range(b)}
    def missing(self,u,z):
        key=(u,z)
        if key not in self.cache:
            v=self.all
            for i in bits(u):
                for j in bits(z): v &= self.abs[1<<i,1<<j]
            self.cache[key]=v
        return self.cache[key]

@lru_cache(None)
def block(Q,ds):
    return Block(Q,ds)

def sweep(m,H,Q,qt,templates,st,hits):
    r=len(H); s=m-len(qt)
    T=tr(H,s)
    L=block(Q,tuple(v.bit_count() for v in T))
    K=block(qt,tuple(v.bit_count() for v in H))
    st["H/Q"]+=1
    if not L.rows or not K.rows: return
    st["both blocks feasible"]+=1
    # alt[e] lists Cartesian products of completion sets giving a valid
    # sole-crossing rectangle for e. The two masks must be chosen globally.
    alt={(i,j):set() for i,row in enumerate(H) for j in bits(row)}
    for z in range(1,1<<s):
        extra=sum(1<<i for i,v in enumerate(H) if not v&z)
        for i,v in enumerate(H):
            jmask=v&z
            if jmask.bit_count()!=1: continue
            bucket=alt[i,jmask.bit_length()-1]
            for p0 in (0,*sub(extra)):
                p=p0|(1<<i)
                for u,w in templates.get((p.bit_count(),z.bit_count()),()):
                    l=L.missing(u,z)
                    if l and (k:=K.missing(w,p)): bucket.add((l,k))
    if not all(alt.values()): return
    st["all edges separately possible"]+=1
    seq=sorted(alt.values(),key=len)
    left,right=L.all,K.all
    while True:
        old=(left,right)
        for rects in seq:
            x=y=0
            for l,k in rects:
                if l&left and k&right: x|=l; y|=k
            left&=x; right&=y
            if not left or not right: return
        if old==(left,right): break
    st["arc-consistent cases"]+=1
    for li in bits(left):
        tick()
        partners=right
        for rects in seq:
            y=0
            for l,k in rects:
                if l>>li&1: y|=k
            partners &= y
            if not partners: break
        for ki in bits(partners):
            tick()
            M=tr(K.rows[ki],r)
            g=tuple(h|(v<<s) for h,v in zip(H,M))+tuple(v|(q<<s) for v,q in zip(L.rows[li],Q))
            st["joint criticality pairs"]+=1
            if not hall(g,2): continue
            st["minimal braces"]+=1
            F=g[:r]+tuple(v&((1<<s)-1) for v in g[r:])
            if mate(F).count(-1)!=1: continue
            if g in hits: continue
            for i,row in enumerate(g):
                for j in bits(row):
                    a=list(g); a[i]^=1<<j
                    assert not hall(a,2)
            hits.add(g)
            print("PASS",m,r,s,g,flush=True)
            augment(g)
            if len(hits)>=2: return

# For a sole-crossing rectangle P+U by Z+W, Hall on cubic sets
# U,W gives |U|+2 <= s-|Z|+|N_Q(U)| and its transpose.
# The two Q edge groups are disjoint, so q >= m+3-r-s.
# Degree sums force h >= max(r,s)+3*(r+s-m)+q, and H is a forest.
try:
    found={10:set(),11:set()}
    for m,r,s in [(10,5,5),(10,4,5),(11,5,6),(11,4,6),(11,5,5)]:
        if len(found[m])>=2: continue
        qmin=max(0,m+3-r-s)
        offset=s+3*(r+s-m)
        HH=heavy(m,r,s,offset+qmin)
        print("profile",m,r,s,"H by h",{h:len(v) for h,v in HH.items()},flush=True)
        for q in range(qmin,r+s-offset):
            st=Counter()
            shapes=Qs(m-r,m-s,q)
            for qi,Q in enumerate(shapes):
                tick()
                qt=tr(Q,m-s); qn=unions(Q); tn=unions(qt)
                tpl=defaultdict(list)
                for u in range(1,1<<(m-r)):
                    for w in sub(((1<<(m-s))-1)^qn[u]):
                        for p in range(1,r+1):
                            z=m-1-u.bit_count()-w.bit_count()-p
                            if not 1<=z<=s: continue
                            if u.bit_count()+2>s-z+qn[u].bit_count(): continue
                            if w.bit_count()+2>r-p+tn[w].bit_count(): continue
                            tpl[p,z].append((u,w))
                for h,hs in HH.items():
                    if h<offset+q: continue
                    for H in hs:
                        tick()
                        sweep(m,H,Q,qt,tpl,st,found[m])
                        if len(found[m])>=2: break
                    if len(found[m])>=2: break
                block.cache_clear()
                if len(found[m])>=2: break
            print("q finished",m,r,s,q,qi+1,len(shapes),dict(st),flush=True)
            if len(found[m])>=2: break
        print("profile finished",m,r,s,flush=True)
except Budget:
    print("budget; unfinished profile",m,r,s,"q",q,"Q index",qi,"counts",dict(st),flush=True)
print("passing seeds by order",found,flush=True)
```
