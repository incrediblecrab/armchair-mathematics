```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np

E=list(comb(range(4),2))
O=[tuple(j for j in range(4) if j!=d) for d in range(4)]
cores={'claw':[(0,1),(0,2),(0,3)],'diamond':E[:-1],
       'C4':[(0,1),(1,2),(2,3),(3,0)],'K4':E}
reps={'claw':[7,31],'diamond':[1,7,31,43,45],'C4':[19,31,63],'K4':[0,7]}
def graph(n,edges):
    a=[0]*n
    for i,j in edges:a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)
def enc(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(comb(q,2)))
def hg(h):
    return graph(4,[e for j,e in enumerate(E) if h>>j&1])
def hset(name):
    g=graph(4,cores[name])
    return {enc(hg(h),p) for h in reps[name] for p in permutations(range(4))
            if enc(g,p)==enc(g,range(4))}
def eh(i,j):
    return 1<<E.index(tuple(sorted((i,j))))
for name in cores:
    H=hset(name)
    N=[sum(h&m==m for h in H) for m in [eh(0,i)|eh(*[j for j in range(1,4) if j!=i])
                                         for i in range(1,4)]]
    print(name,"allowed labeled masks",sorted(H),"compatible masks for each matching",N)
    # A neighbor exists in each other winning vacancy set, so we can
    # choose the edges of ANY complementary pair independently.
    if name=='K4':assert N==[0,0,0]
    if name in ('claw','diamond'):
        for h in H:
            triangles=[(1,2,3)] if name=='claw' else [(0,2,3),(1,2,3)]
            for q in triangles:
                assert sum(bool(h&eh(i,j)) for i,j in comb(q,2))%2==0
            must=[(0,j) for j in (1,2,3)] if name=='claw' else [(0,1)]
            assert all(h&eh(i,j) for i,j in must)

# On three nonempty classes with even parity on EVERY transversal,
# edges are exactly inequality of one bit per vertex (fix reference
# vertices in two classes and apply the parity identity). If any class
# is monochromatic, both other classes are entirely the opposite color
# because every vertex needs a neighbor in the monochromatic class.
# Those other two classes then have no edges. So both bits occur in
# each class. In the diamond the two even triangles share classes 2,3;
# their bit assignments agree after at most one global bit flip.
# Pin one vertex of each mandatory bit in each class. All other
# vertices, including arbitrary multiple-core traces, are still allowed.
F=np.zeros((1024,32),bool)
F2=np.zeros((2,64,16,16),bool)
F6=set()
for p in permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    F6.add(enc(a,range(6)))
    F[enc(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,enc(a,range(4)),a[4]&15,a[5]&15]=1
Fa=F.any(axis=1)
paw=graph(4,[(0,1),(1,2),(2,0),(0,3)])
p4=graph(4,[(0,1),(1,2),(2,3)])
anti4={enc(g,p) for g in (p4,paw) for p in permutations(range(4))}
anti5={enc(graph(5,zip(p,p[1:])),range(5)) for p in permutations(range(5))}
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u
def pack(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
def projection(T,q):
    return sum(((T>>v)&1)<<i for i,v in enumerate(q))
@lru_cache(None)
def copindex(b):
    cs=list(cwr(range(b),3))
    return cs,{c:i for i,c in enumerate(cs)}
def templates(name):
    classes=[[0]]+[[0,1] for _ in range(3)] if name=='claw' else [[0,1] for _ in range(4)]
    labels=[(d,x) for d in range(4) for x in classes[d]]
    internal=[d for d in range(4) if len(classes[d])==2]
    for h in range(1<<len(internal)):
        es=cores[name].copy()+[(d,4+i) for i,(d,x) in enumerate(labels)]
        for (i,(d,x)),(j,(e,y)) in comb(enumerate(labels),2):
            if d==e:
                edge=h>>internal.index(d)&1
            else:
                edge=(name=='claw' and d==0) or (name=='diamond' and (d,e)==(0,1)) or x!=y
            if edge:es.append((4+i,4+j))
        yield h,graph(4+len(labels),es),tuple((O[d],4+i) for i,(d,x) in enumerate(labels))
def allowed(a,old):
    b=len(a)
    T=(np.arange(1<<b,dtype=np.int32) if old is None else
       np.r_[old,old+(1<<(b-1))])
    ok=(T&15)!=0
    qs=(comb(range(b),5) if old is None else
        (q+(b-1,) for q in comb(range(b-1),4)))
    for q in qs:
        h=enc(a,q)
        if Fa[h]:ok&=~F[h,projection(T,q)]
    return T[ok]
def pairrows(a,T):
    n=len(T);w=(n+7)//8
    P=np.full((2,n,w),255,np.uint8)
    for q in comb(range(len(a)),4):
        ff=F2[:,enc(a,q)]
        if not ff.any():continue
        v=projection(T,q);cl=np.arange(16)[:,None]==v
        # For a fixed projection z, forbidden partners form a union of
        # projection classes. Pack these rows before broadcasting them.
        bad=np.packbits(ff[:,:,v],axis=2,bitorder='little')
        P &= ~bad[:,v,:]
    return [[int.from_bytes(row.tobytes(),'little')&((1<<n)-1) for row in P[e]]
            for e in range(2)]
def extend(a,t):
    b=len(a)
    return tuple(m|(((t>>i)&1)<<b) for i,m in enumerate(a))+(t,)
def examine(name,a,req,parent):
    b=len(a);cs,ix=copindex(b);H=hset(name)
    T=allowed(a,None if parent is None else parent[0])
    nt=len(T);full=(1<<(b+nt))-1;fpin=(1<<b)-1
    best=None;key=(10**9,10**9)
    def prop(c,S,tag,prio):
        nonlocal key,best
        k=(S.bit_count(),prio)
        if k<key:key=k;best=(c,S,tag)
    # Exact requirements on existence; no upper bound on G.
    for k,Hbad in [(4,anti4),(5,anti5)]:
        for q in comb(range(b),k):
            if enc(a,q) not in Hbad:continue
            u=sum(1<<v for v in q)
            z=u
            for v in q:z|=a[v]
            anti=fpin^z
            if k==4 and anti:continue
            if k==5 and any(anti&~(a[v]|1<<v) for v in bits(anti)):continue
            w=pack((T&u)==0)
            if not w:return None,'anti'+str(k)
            prop(None,w,'anti'+str(k),3)
    for v in range(4,b):
        for j in range(b):
            if v!=j and not(a[v]&~(a[j]|1<<j)):
                w=pack(((T>>v)&1!=0)&((T>>j)&1==0))
                if not w:return None,'fold'
                prop(None,w,'fold',2)
    P=pairrows(a,T)
    # Every pinned P5 needs two nonadjacent antineighbors. Test joint
    # existence, allowing two distinct vertices of the same extra type.
    for q in comb(range(b),5):
        if enc(a,q) not in anti5:continue
        u=sum(1<<v for v in q);z=u
        for v in q:z|=a[v]
        anti=fpin^z
        if any(anti&~(a[v]|1<<v) for v in bits(anti)):continue
        ee=pack((T&u)==0)
        cand=0
        for j in bits(ee):
            if anti&~int(T[j]) or P[0][j]&ee:cand|=1<<j
        if not cand:return None,'anti5-pair'
        prop(None,cand,'anti5-pair',3)
    B=[m|1<<v|pack((T>>v)&1)<<b for v,m in enumerate(a)]
    B+=[int(t)|1<<(b+j)|P[1][j]<<b for j,t in enumerate(T)]
    L=[full&~(B[i]|B[j]|B[k]) for i,j,k in cs]
    if parent is not None:
        ot,ol=parent;m=b-1
        vs=np.r_[np.arange(m),m+np.searchsorted(ot,a[-1]),
                 m+np.searchsorted(ot,T&((1<<m)-1))]
        for c,om in zip(copindex(m)[0],ol):
            if not om:L[ix[c]]=0
            else:
                sel=np.unpackbits(np.frombuffer(om.to_bytes((m+len(ot)+7)//8,'little'),
                                                np.uint8),bitorder='little')
                L[ix[c]] &= pack(sel[vs])
    marks=[[v for c,v in req if c==o] for o in O]
    for q in product(*marks):
        h=enc(a,q)
        if h not in H:return None,'transversal'
        for d,o in enumerate(O):
            mask=sum(eh(d,i) for i in range(4) if i!=d)
            hs=np.full(nt,h&~mask,dtype=np.int32)
            hp=np.full(b,h&~mask,dtype=np.int32)
            for i in range(4):
                if i!=d:
                    hs|=((T>>q[i])&1)*eh(d,i)
                    hp|=np.array([(m>>q[i])&1 for m in a])*eh(d,i)
            L[ix[o]] &= pack(np.isin(hp,list(H)))|pack(np.isin(hs,list(H)))<<b
    steps=[list(bits(m|1<<v)) for v,m in enumerate(a)]
    M=[{ix[tuple(sorted(t))] for t in product(*(steps[v] for v in c))} for c in cs]
    while True:
        if not all(L[ix[c]]>>v&1 for c,v in req):return None,'game'
        pre={}
        for m in set(L):
            v=0
            for j in bits(m):v|=B[j]
            pre[m]=v
        R=[pre[m] for m in L];U=L.copy()
        for i,ds in enumerate(M):
            v=L[i]
            if v:
                for j in ds:
                    v&=R[j]
                    if not v:break
            U[i]=v
        if U==L:break
        L=U
    for i,c in enumerate(cs):
        if not L[i]&fpin:prop(c,L[i]>>b,'opening',int(c not in O))
    for c,r in req:
        for j in M[ix[c]]:
            w=L[j]&B[r]
            if not w&fpin:prop(cs[j],w>>b,'reply',int(cs[j] not in O))
    return (T,L,best),'ok'

start=time.monotonic()
for name in ('claw','diamond'):
    # Core automorphisms preserving the template: freely permute claw
    # leaves; independently exchange the two hubs or the two tips of
    # the diamond. Keep one representative per internal-edge orbit.
    todo=[]
    for h,a,req in templates(name):
        g=graph(4,cores[name]);ds=list(range(1,4)) if name=='claw' else list(range(4))
        aut=[p for p in permutations(range(4)) if enc(g,p)==enc(g,range(4))]
        if any(sum(((h>>ds.index(p[d]))&1)<<j for j,d in enumerate(ds))<h for p in aut):
            continue
        todo.append((h,a,req))
    for jj,(h,a,req) in enumerate(todo):
        bad=sum(enc(a,q) in F6 for q in comb(range(len(a)),6))
        if bad:
            print(name,h,'EXCLUDED: template induced P6 count',bad,flush=True)
            continue
        cnt=Counter();why=Counter();root=[];front=[]
        end=min(start+275,time.monotonic()+max(2,(start+275-time.monotonic())/
                (len(todo)-jj+(9 if name=='claw' else 0))))
        def visit(a,req,parent,dep):
            if time.monotonic()>end:return -1
            cnt[dep]+=1
            z,reason=examine(name,a,req,parent)
            if z is None:why[reason]+=1;return 0
            T,L,ob=z
            if not dep:root.append((len(T),None if ob is None else (ob[2],ob[1].bit_count())))
            if ob is not None and not ob[1]:why[ob[2]]+=1;return 0
            if dep==3 or ob is None:
                front.append((len(T),None if ob is None else (ob[2],ob[1].bit_count())))
                return 1
            c,S,tag=ob
            for j in bits(S):
                v=visit(extend(a,int(T[j])),req+(((c,len(a)),) if c else ()),(T,L),dep+1)
                if v:return v
            return 0
        v=visit(a,req,None,0)
        print(name,'same-class edge mask',h,{0:'EXCLUDED',1:'frontier',-1:'budget'}[v],
              'visited',dict(cnt),'cuts',dict(why),'root',root,'frontier',front,flush=True)
```
