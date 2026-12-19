```python
from itertools import combinations as C
from collections import Counter
from time import monotonic
from random import Random
from math import comb
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
rng=Random(42214)
seed=0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0cffddc0
steps=((0,5),(1,5),(1,4),(2,4),(2,3))
data={}
for n in (23,24,25):
    es=list(C(range(n),2))
    E={q:i for i,q in enumerate(es)}
    four=np.array([[E[e] for e in C(q,2)] for q in C(range(n),4)],dtype=np.int16)
    qs=np.array(list(C(range(n),4)),dtype=np.int16)
    if n==25:
        data[n]=(es,E,four,qs,None)
        continue
    five=np.array(list(C(range(n),5)),dtype=np.int16)
    ix=np.zeros((n,n),dtype=np.int16)
    for (i,j),x in E.items(): ix[i,j]=ix[j,i]=x
    cases=[]
    for r in range(6):
        w=list(range(5)); w.insert(r,-1)
        core=[];links=[]
        for i,j in steps:
            a,b=w[i],w[j]
            if -1 in (a,b):links.append(max(a,b))
            else:core.append(ix[five[:,a],five[:,b]])
        lo=five[:,r-1]+1 if r else np.zeros(len(five),dtype=np.int16)
        hi=five[:,r] if r<5 else np.full(len(five),n,dtype=np.int16)
        cases.append((np.stack(core,axis=1),five[:,links]+1,lo,hi))
    data[n]=(es,E,four,qs,cases)

def array(n,m):
    return np.frombuffer(m.to_bytes((comb(n,2)+7)//8,'little'),dtype=np.uint8)
def reds(n,m):
    return np.unpackbits(array(n,m),bitorder='little',count=comb(n,2)).astype(bool)
def project(n,m,drop):
    keep=[i for i in range(n) if i!=drop]
    es,E,*_=data[n]
    return sum(1<<j for j,(a,b) in enumerate(data[n-1][0]) if m>>E[keep[a],keep[b]]&1)
def extend(n,m,g,bl):
    old=[i for i in range(n+1) if i!=g]
    newE=data[n+1][1]
    result=0
    for i,(a,b) in enumerate(data[n][0]):
        if m>>i&1:result|=1<<newE[old[a],old[b]]
    for a,h in enumerate(old):
        if not bl>>a&1:result|=1<<newE[min(g,h),max(g,h)]
    return result

def verify(m):
    es,E,*_=data[25]
    R={e for i,e in enumerate(es) if m>>i&1}
    K=sum(all(e in R for e in C(q,2)) for q in C(range(25),5))
    P=sum(not any(x in R for x in ((a,f),(b,f),(b,e),(c,e),(c,d)))
          for a,b,c,d,e,f in C(range(25),6))
    deg=[sum(i in e for e in R) for i in range(25)]
    assert K==P==0 and max(deg) in (17,18)
    for k,b in ((2,12),(3,5)):
        for q in C(range(25),k):
            if all(e in R for e in C(q,2)):
                assert sum(all((min(i,h),max(i,h)) in R for i in q)
                           for h in range(25) if h not in q)<=b
    print("25 CERT",hex(m),"all 53130 K5 and 177100 AP6 counts",K,P,
          "red edges",len(R),"degrees",deg,flush=True)

def restrictions(n,m):
    es,E,four,qs,cases=data[n]
    R=reds(n,m)
    A=[0]*n
    for i,(a,b) in enumerate(es):
        if R[i]:A[a]|=1<<b;A[b]|=1<<a
    K=qs[np.all(R[four],axis=1)]+1
    rules=set()
    for core,links,lo,hi in cases:
        good=~np.any(R[core],axis=1)
        for link,l,h in zip(links[good].tolist(),lo[good].tolist(),hi[good].tolist()):
            rules.add((l,h,tuple(sorted(link))))
    return A,K.tolist(),rules

# For six original 24-vertex cores, independently count (without a SAT
# solver) ALL legal maximum-degree new rows at every insertion gap.
def exhaustive_rows(n,m):
    A,K,rules=restrictions(n,m)
    full=(1<<n)-1
    km=[sum(1<<(i-1) for i in q) for q in K]
    total=Counter();nodes=0
    for g in range(n+1):
        block=0;bad=[0]*n
        for lo,hi,link in rules:
            if not lo<=g<=hi:continue
            if len(link)==1:block|=1<<(link[0]-1)
            else:
                i,j=(x-1 for x in link)
                bad[i]|=1<<j;bad[j]|=1<<i
        for d in (17,18):
            if max(x.bit_count() for x in A)>d:continue
            must=sum(1<<i for i in range(n) if A[i].bit_count()==d)
            if must&block or any(bad[i]&must for i in range(n) if must>>i&1):continue
            avail=full&~(must|block)
            for i in range(n):
                if must>>i&1:avail&=~bad[i]
            def dfs(B,U,todo):
                nonlocal nodes
                nodes+=1
                rem=n-d-B.bit_count()
                if rem<0 or U.bit_count()<rem:return
                if rem==0:
                    if not todo:
                        total[d]+=1
                        verify(extend(n,m,g,B))
                    return
                if todo:
                    choices=min((q&U for q in todo),key=int.bit_count)
                    if not choices:return
                else:choices=U
                while choices:
                    z=choices&-choices;choices-=z
                    U^=z
                    i=z.bit_length()-1
                    dfs(B|z,U&~bad[i],[q for q in todo if not q&z])
            dfs(must,avail,[q for q in km if not q&must])
    return sorted(total.items()),nodes

badvertices=(0,2,4,5,10,14)
pool=[project(25,seed,v) for v in badvertices]
for v,m in zip(badvertices,pool):
    count,nodes=exhaustive_rows(24,m)
    print("delete zero-based",v,"N24 red edges",m.bit_count(),
          "certified maximum-pivot extensions by degree",count,"DFS nodes",nodes,flush=True)

def row_solver(n,m,seen,limit,final):
    A,K,rules=restrictions(n,m)
    # x_i = blue from insertion to old vertex i. Cut variables G_j mean
    # at least j old vertices lie before the insertion.
    top=2*n
    F=K[:]
    F.extend([[-(n+j+1),n+j] for j in range(1,n)])
    for lo,hi,link in rules:
        c=[-x for x in link]
        if lo:c.append(-(n+lo))
        if hi<n:c.append(n+hi+1)
        F.append(c)
    def bound(xs,b,lower=False):
        nonlocal top
        if lower:xs,b=[-x for x in xs],len(xs)-b
        if b<0:F.append([])
        elif b==0:F.extend([[-x] for x in xs])
        elif b<len(xs):
            cc=CardEnc.atmost(lits=xs,bound=b,top_id=top,encoding=EncType.seqcounter)
            top=cc.nv;F.extend(cc.clauses)
    xs=list(range(1,n+1))
    if final:
        bound(xs,6,True);bound(xs,7)
    else:
        bound(xs,5,True)
        bound(xs,min(11,m.bit_count()+23-192))
    # No vertex in either the core or the enlarged graph may exceed 18.
    for i in range(n):
        if A[i].bit_count()>18:return []
        if A[i].bit_count()==18:F.append([i+1])
    # Preserve* all saturated common-neighbour caps when a row is added.
    # A red clique within the core, already having the maximum common
    # neighbourhood, cannot receive a further common red neighbour.
    for i in range(n):
        opt=A[i]&~((1<<(i+1))-1)
        while opt:
            z=opt&-opt;opt-=z;j=z.bit_length()-1
            X=A[i]&A[j]
            if X.bit_count()==12:F.append([i+1,j+1])
            Q=X&~((1<<(j+1))-1)
            while Q:
                t=Q&-Q;Q-=t;k=t.bit_length()-1
                if (X&A[k]).bit_count()==5:F.append([i+1,j+1,k+1])
    # If the new degree is 17 and a previous vertex has degree 18,
    # the new vertex is not a maximum. If an old vertex is degree 17,
    # it must get a blue link in that branch. Use a selector.
    if final:
        top+=1; exact17=top
        if any(x.bit_count()==18 for x in A):F.append([-exact17])
        for i in range(n):
            if A[i].bit_count()==17:F.append([-exact17,i+1])
        for is17,b in ((True,7),(False,6)):
            cc=CardEnc.equals(lits=xs,bound=b,top_id=top,encoding=EncType.seqcounter)
            top=cc.nv
            F.extend(([-exact17] if is17 else [exact17])+c for c in cc.clauses)
    out=[]
    with Solver(name='m22',bootstrap_with=F) as s:
        for it in range(limit):
            s.set_phases([(x if rng.random()<0.38 else -x) for x in xs]+
                         [n+j if j<=n//2 else -(n+j) for j in range(1,n+1)])
            if not s.solve():break
            pos=set(s.get_model())
            g=sum(n+j in pos for j in range(1,n+1))
            bl=sum(1<<i for i in range(n) if i+1 in pos)
            M=extend(n,m,g,bl)
            if final:
                verify(M)
                return [M]
            if M not in seen:
                out.append(M)
                if len(out)==2:break
            # Occasionally forbid the row at every gap to diversify.
            clause=[-x if x in pos else x for x in xs]
            if rng.randrange(3)==0:
                if g:clause.append(-(n+g))
                if g<n:clause.append(n+g+1)
            s.add_clause(clause)
    return out

seen=set(pool);done=set(pool);seencores=set();hist=Counter()
queue=pool[:];found=False
for it in range(100000):
    if monotonic()-start>252 or found:break
    if not queue:queue=pool[:]
    i=rng.randrange(len(queue))
    m=queue[i];queue[i]=queue[-1];queue.pop()
    if rng.random()<.30 and pool:m=rng.choice(pool)
    D=list(range(24));rng.shuffle(D)
    for v in D[:4]:
        cm=project(24,m,v)
        if cm in seencores:continue
        seencores.add(cm)
        for child in row_solver(23,cm,seen,12,False):
            if child in seen:continue
            seen.add(child);queue.append(child)
            hist[child.bit_count()]+=1
            if len(pool)<4000:pool.append(child)
            elif rng.random()<.2:pool[rng.randrange(6,len(pool))]=child
            if row_solver(24,child,(),1,True):
                found=True;break
            done.add(child)
        if found or monotonic()-start>252:break
print("distinct 23-cores used for neighbourhood mutations",len(seencores),
      "distinct 24-avoiders fully searched for both max-pivot degrees",len(done),
      "new core histogram",sorted(hist.items()),"found",found,
      "elapsed",round(monotonic()-start,1),flush=True)
```
