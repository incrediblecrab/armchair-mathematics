```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def bank(drop):
    P = [p for p in combinations(range(6),2)
         if not drop or p not in ((0,1),(2,3),(4,5))]
    return [sum(1<<j for j,y in enumerate(P) if not set(x).intersection(y)) for x in P]

def template(core,AA,BB):
    q=len(core)
    A=list(range(q,q+len(AA)))
    B=list(range(q+len(AA),q+len(AA)+len(BB)))
    g=core[:] + [0]*(len(A)+len(B))
    for d,t in zip(A+B,AA+BB):
        g[d]=t
        for v in bits(t):
            g[v] |= 1<<d
    for a in A:
        for b in B:
            g[a] |= 1<<b
            g[b] |= 1<<a
    E=list(combinations(A,2))+list(combinations(B,2))
    return g,A,B,E

def complete(g,E,s):
    h=g[:]
    for j in bits(s):
        x,y=E[j]
        h[x]|=1<<y
        h[y]|=1<<x
    return h

def valid_masks(g,E):
    # Enumerate feasible ordered P6s symbolically. A path imposes only the
    # edge/nonedge decisions on pairs of its vertices with a free variable.
    n=len(g)
    full=(1<<n)-1
    poss=complete(g,E,(1<<len(E))-1)
    var=[[0]*n for _ in range(n)]
    for j,(u,v) in enumerate(E):
        var[u][v]=var[v][u]=1<<j
    bad=set()
    def dfs(p,av,yes,no):
        v=p[-1]
        for w in bits(av & poss[v]):
            y=yes | var[v][w]
            z=no
            for u in p[:-1]:
                z |= var[u][w]
            if len(p)==5:
                if p[0]<w:
                    bad.add((y,z))
            else:
                dfs(p+(w,), av & ~g[v] & ~(1<<w),y,z)
    for v in range(n):
        dfs((v,),full ^ (1<<v),0,0)
    vals=np.arange(1<<len(E),dtype=np.int32)
    ok=np.ones(vals.shape,dtype=bool)
    for yes,no in bad:
        ok &= (vals & (yes|no))!=yes
    return set(map(int,vals[ok]))

def group(g,q,E):
    G=nx.Graph()
    for i,adj in enumerate(g):
        G.add_node(i,core=(i<q))
        G.add_edges_from((i,j) for j in bits(adj) if j<i)
    idx={e:i for i,e in enumerate(E)}
    gm=nx.algorithms.isomorphism.GraphMatcher(
        G,G,node_match=lambda a,b:a["core"]==b["core"])
    return {tuple(1<<idx[tuple(sorted((p[x],p[y])))] for x,y in E)
            for p in gm.isomorphisms_iter()}

def coconnected(g,side):
    target=sum(1<<v for v in side)
    S=1<<side[0]
    while True:
        t=S
        for v in bits(S):
            t |= target & ~g[v]
        if S==t:
            return S==target
        S=t

def game(g,A=(),B=(),k=3):
    n=len(g)
    N=[t|1<<i for i,t in enumerate(g)]
    H=np.array(N,dtype=np.uint64)
    full=np.uint64((1<<n)-1)
    shape=(n,)*k
    def axis(t,i):
        return t.reshape((1,)*i+(n,)+(1,)*(k-1-i))
    X=np.full(shape,full)
    legal=np.ones(shape,dtype=bool)
    for i in range(k):
        X &= ~axis(H,i)
    for side in (A,B):
        if side:
            present=np.zeros(shape,dtype=bool)
            for i in range(k):
                present |= axis(np.array([v in side for v in range(n)]),i)
            legal &= present
    X[~legal]=0
    reps=tuple(np.array([c for c in combinations_with_replacement(range(n),k)
                         if legal[c]],dtype=np.intp).T)
    hist=[]
    moves=[list(bits(t)) for t in N]
    while True:
        x=X[reps]
        hist.append((sum(int(t).bit_count() for t in x),int(np.count_nonzero(x))))
        R=np.zeros_like(X)
        for i,t in enumerate(H):
            R |= np.where(X&t,np.uint64(1<<i),np.uint64(0))
        R[~legal]=full
        for i in range(k):
            old=R.swapaxes(0,i)
            new=np.empty_like(old)
            for j,ix in enumerate(moves):
                new[j]=np.bitwise_and.reduce(old[ix],axis=0)
            R=new.swapaxes(0,i)
        Y=X&R
        if np.array_equal(X,Y):
            return len(x),hist
        X=Y

def pathcount(g,k):
    def dfs(v,av,left):
        nxt=g[v]&av
        if left==1:
            return nxt.bit_count()
        return sum(dfs(w,av & ~g[v],left-1) for w in bits(nxt))
    return sum(dfs(v,((1<<len(g))-1)^(1<<v),k-1) for v in range(len(g)))//2

for name,core,AA,BB in [
    ("eight-b",[98,133,74,148,104,145,21,42],[9,18,36,192],[0]),
    ("eight-c",[186,185,248,87,79,199,188,103],[8,16,32,128],[1,2,4,64]),
    ("rook",[sum(1<<j for j in range(9) if i!=j and
                 (i//3==j//3 or i%3==j%3)) for i in range(9)],[84,161,266],[0]),
    ("six-minus, both",bank(True),[63,195,802,3123],[51]),
    ("six-full, both",bank(False),[17023,17286,19525,28707],[615]),
    ("six-minus, blank",bank(True),[15,240,1348,2696],[0]),
    ("six-full, blank",bank(False),[31,481,3618,12868,21640],[0])]:
    g,A,B,E=template(core,AA,BB)
    valid=valid_masks(g,E)
    count=len(valid)
    perms=group(g,len(core),E)
    cases=Counter()
    first={}
    while valid:
        s=min(valid)
        orb={sum(p[j] for j in bits(s)) for p in perms}
        assert orb<=valid
        valid.difference_update(orb)
        h=complete(g,E,s)
        coc=coconnected(h,A) and coconnected(h,B)
        op,rh=game(h,A,B)
        survives=(rh[-1][1]==op)
        if survives:
            assert pathcount(h,6)==0
            u,uh=game(h)
            if uh[-1][1]==u:
                tag="unrestricted evasion"
            else:
                v,vh=game(h,k=2)
                tag="c=3" if vh[-1][1]==v else "c<=2"
            key=(coc,tag)
            if key not in first:
                first[key]=(s,len(h),pathcount(h,5),op,rh,u,uh)
        else:
            tag="restricted cops"
        cases[coc,tag,"orbits"]+=1
        cases[coc,tag,"labelled"]+=len(orb)
    print(name,"edge masks",1<<len(E),"P6-free",count,
          "by (both sides complement-connected,outcome,count type)",sorted(cases.items()),
          "first survivor per type (mask,n,P5,restricted and unrestricted histories)",first,flush=True)
```
