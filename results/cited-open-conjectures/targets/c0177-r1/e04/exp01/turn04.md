```python
import itertools, time, math
from collections import Counter, defaultdict
import networkx as nx
from pysat.solvers import Minisat22

start=time.monotonic()
S=(1,1,2,3)
P=[p for p in itertools.product(*(range(s+1) for s in S)) if p.count(0)==1]
ALL=(1<<17)-1
K=[sum(1<<j for j,q in enumerate(P) if all(x+y+1>s for x,y,s in zip(p,q,S))) for p in P]
def bitids(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def acc(m):
    a=0
    for i in bitids(m): a |= K[i]
    return a
def egs(A):
    return [(u,v) for u,row in enumerate(A) for v in bitids(row>>(u+1)) for v in (v+u+1,)]
def edge(A,u,v):
    A[u]^=1<<v; A[v]^=1<<u
def sub(A,es):
    B=list(A)+[0]*len(es)
    for r,(u,v) in enumerate(es,len(A)):
        edge(B,u,v); edge(B,u,r); edge(B,r,v)
    return B
def graph(A):
    g=nx.Graph(); g.add_nodes_from(range(len(A))); g.add_edges_from(egs(A)); return g
def g6(A): return nx.to_graph6_bytes(graph(A),header=False).strip().decode()
def layers(A,i,cut=None):
    f=1<<i; seen=f; d=0
    while f:
        yield f
        if d==cut: break
        t=0
        for u in bitids(f): t|=A[u]
        f=t&~seen; seen|=f; d+=1
def inv(A):
    return [tuple((f.bit_count(),sum((A[u]&f).bit_count() for u in bitids(f))) for f in layers(A,i))
            for i in range(len(A))]
def generate(by,n):
    bins=defaultdict(list); out=[]
    def add(B):
        rows=inv(B); k=tuple(sorted(rows)); b=bins[k]
        g=graph(B)
        nx.set_node_attributes(g,dict(enumerate(rows)),"sig")
        if not any(nx.is_isomorphic(g,h,node_match=lambda x,y:x["sig"]==y["sig"]) for h in b):
            out.append(tuple(B)); b.append(g)
    x,y=n-2,n-1
    for A in by[n-2]:
        for e,f in itertools.combinations(egs(A),2):
            B=sub(A,(e,f)); edge(B,x,y); add(B)
        for v,row in enumerate(A):
            a,b,c=bitids(row)
            B=list(A)+[0,0]
            for i,j in [(v,b),(v,c),(v,x),(x,y),(y,v),(x,b),(y,c)]: edge(B,i,j)
            add(B)
    for A in by.get(n-4,[]):
        w,x,y,z=range(n-4,n)
        for a,b in egs(A):
            B=list(A)+[0]*4
            for i,j in [(a,b),(a,w),(w,x),(w,y),(x,y),(x,z),(y,z),(z,b)]: edge(B,i,j)
            add(B)
    for i in range(4,(n-2)//2+1,2):
        for A in by[i]:
            for B in by[n-2-i]:
                for e in egs(A):
                    L=sub(A,(e,)); off=len(L)
                    for f in egs(B):
                        J=L+[v<<off for v in sub(B,(f,))]
                        edge(J,i,n-1); add(J)
    return out

def cnf(A):
    clauses=[]
    for u in range(len(A)):
        vs=[4*u+i+1 for i in range(4)]
        clauses.append(vs); clauses.extend([-a,-b] for a,b in itertools.combinations(vs,2))
        for d,f in enumerate(layers(A,u,3)):
            if not d: continue
            for v in bitids(f & ~((1<<(u+1))-1)):
                for c in ((0,1,2,3) if d==1 else (2,3) if d==2 else (3,)):
                    clauses.append([-vs[c],-(4*v+c+1)])
    return clauses
def rootmask(A,r):
    n=len(A); cls=cnf(A); bounds=[]; z=4*n
    fs=list(layers(A,r,2))+[0,0]
    for c,s in enumerate(S):
        ball=0
        for t in range(1,s+1):
            ball |= fs[t-1]
            if t==1: h=-(4*r+c+1)
            else:
                z+=1; h=z
                xs=[4*v+c+1 for v in bitids(ball)]
                cls.extend([-h,-x] for x in xs); cls.append([h]+xs)
            bounds.append((c,t,h))
    with Minisat22(bootstrap_with=cls) as q:
        m=0
        for i in (0,1,2,3,4,5,12,13,14,15,16):
            p=P[i]
            if q.solve(assumptions=[h if p[c]>=t else -h for c,t,h in bounds]):
                m |= 1<<i
                if i<6: m |= 1<<(i+6)
    return m

by={4:[(14,13,11,7)]}
expect={4:1,6:2,8:5,10:19,12:85,14:509,16:4060}
counts=Counter(); rep={}; known_a=set(); hard={}; processed=Counter()
for n in range(4,17,2):
    if n>4: by[n]=generate(by,n)
    assert len(by[n])==expect[n],(n,len(by[n]))
    print("Cubic census",n,len(by[n]),"elapsed",round(time.monotonic()-start,1),flush=True)
    hn=[]; hd=0
    for A in by[n]:
        if max(sum(1 for _ in layers(A,i)) for i in range(n))!=4: continue
        hd+=1
        with Minisat22(bootstrap_with=cnf(A)) as q:
            if not q.solve(assumptions=[-(4*i+4) for i in range(n)]): hn.append(g6(A))
    print("Diameter 3:",n,hd,"require D:",hn,flush=True)
    hard[n]=hn
    for index,A in enumerate(by[n]):
        for e in egs(A):
            B=sub(A,(e,)); m=rootmask(B,n); counts[m]+=1; processed[n]+=1
            if m not in rep: rep[m]=(g6(A),e)
        if n==16 and (index+1)%1000==0:
            print("Finished order-16 cores",index+1,"distinct exact masks",len(rep),
                  "elapsed",round(time.monotonic()-start,1),flush=True)
    al=set(map(acc,rep))
    print("All leaf edges through order",n,"total",sum(counts.values()),"distinct exact masks",len(rep),
          "acceptance alphabet",sorted(al),"elapsed",round(time.monotonic()-start,1),flush=True)
    for a in sorted(al-known_a):
        m=next(m for m in rep if acc(m)==a)
        print("First occurrence of acceptance",a,"excluded indices",list(bitids(ALL^a)),
              "exact mask",m,"recipe",rep[m],flush=True)
    known_a=al
    if n>=14:
        print("All exact masks through",n,sorted(rep),flush=True)
        print("Representatives of acceptance masks",[(a,next((m,rep[m]) for m in rep if acc(m)==a)) for a in sorted(al)],flush=True)
    bad=[(m,k) for m in rep for k in rep if k>=m and not acc(m)&k]
    print("Incompatible unordered pairs including self:",bad[:12],flush=True)
    if bad:
        def make(m):
            s,e=rep[m]; g=nx.from_graph6_bytes(s.encode())
            A=[sum(1<<j for j in g[i]) for i in g]
            return sub(A,[e]),len(A)
        m,k=bad[0]; L,r=make(m); R,t=make(k); off=len(L)
        J=L+[v<<off for v in R]; edge(J,r,off+t)
        with Minisat22(bootstrap_with=cnf(J)) as q: assert not q.solve()
        print("Direct joined UNSAT graph6",g6(J),"recipes",rep[m],rep[k],flush=True)
        break
print("Leaf placements by order",dict(processed),"pair types",math.comb(len(rep)+1,2),flush=True)
```
