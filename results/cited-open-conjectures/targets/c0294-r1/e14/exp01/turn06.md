```python
from itertools import combinations, permutations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

@lru_cache(None)
def patterns(a,b):
    m=a+b
    nxt=list(range(1,a))+[0]+list(range(a+1,m))+[a]
    out=[]
    for p in permutations(range(m)):
        if any(i==j for i,j in enumerate(p)): continue
        seen=set(); parts=[]
        for i in range(m):
            if i in seen: continue
            part=[]
            while i not in seen:
                seen.add(i); part.append(p[i]); i=nxt[p[i]]
            parts.append(part)
        if len(parts)<=2:
            out.append((p,tuple(parts[0]) if len(parts)==2 else ()))
    return out

def test(P,Q,I,J,radius,limit=15):
    # A0 -> B0, A1 -> B[-1]; BJ -> AI, B[J+1] -> A[I-1].
    # Compress only the gaps beyond the marked neighborhoods. Each compressed
    # jump is mandatory in every exchange, and is NOT assumed to be a real arc.
    cores=({0,1,I,(I-1)%P},{0,Q-1,J,(J+1)%Q})
    orig=[sorted({(v+d)%L for v in core for d in range(-radius,radius+1)})
          for core,L in zip(cores,(P,Q))]
    A=list(range(len(orig[0]))); B=list(range(len(A),len(A)+len(orig[1])))
    n=len(A)+len(B)
    maps=[dict(zip(pos,C)) for pos,C in zip(orig,(A,B))]
    nxt=[0]*n; dist=[0]*n
    for C,pos,L in zip((A,B),orig,(P,Q)):
        for t,x in enumerate(C):
            nxt[x]=C[(t+1)%len(C)]
            dist[x]=(pos[(t+1)%len(C)]-pos[t])%L or L
    fixed={i for i in range(n) if dist[i]>1}
    def e(i,j): return 1+i*n+j
    def z(i,j): return 1+n*n+min(i,j)*n+max(i,j)
    s=Solver(name="cadical195")
    h=Solver(name="cadical195")
    add=s.add_clause
    for i,j in combinations(range(n),2):
        a,b,c=e(i,j),e(j,i),z(i,j)
        add([a,b,c]);add([-a,-b]);add([-b,-c]);add([-a,-c])
    for i,j,k in combinations(range(n),3):
        a,b,c=z(i,j),z(j,k),z(i,k)
        add([-a,-b,c]);add([-a,-c,b]);add([-b,-c,a])
    for i in range(n):
        if i not in fixed: add([e(i,nxt[i])])
    aa,bb=maps
    for x,y in ((aa[0],bb[0]),(aa[1],bb[Q-1]),(bb[J],aa[I]),(bb[(J+1)%Q],aa[(I-1)%P])):
        add([e(x,y)])
    # Full lex-improving exchanges using up to four non-mandatory tails.
    for m in (2,3,4):
        for a in range(1,m):
            for U in combinations([i for i in A if i not in fixed],a):
                for V in combinations([i for i in B if i not in fixed],m-a):
                    tails=U+V
                    heads=tuple(nxt[i] for i in tails)
                    seg=[]
                    for X,off,L,pos in ((U,0,P,orig[0]),(V,len(A),Q,orig[1])):
                        seg.extend((pos[j-off]-pos[i-off])%L or L for i,j in zip(X,X[1:]+X[:1]))
                    for p,part in patterns(a,m-a):
                        if part:
                            t=sum(seg[i] for i in part)
                            if min(t,P+Q-t)>=min(P,Q): continue
                        if any(heads[j]==tails[i] for i,j in enumerate(p)): continue
                        add([-e(tails[i],heads[j]) for i,j in enumerate(p)])
    # An independent assignment solver finds an unrestricted single cycle on
    # all retained vertices, subject only to preserving the compressed paths.
    for i in range(n):
        for ids in ([e(i,j) for j in range(n) if j!=i],
                    [e(j,i) for j in range(n) if j!=i]):
            h.add_clause(ids)
            for x,y in combinations(ids,2): h.add_clause([-x,-y])
        if i in fixed: h.add_clause([e(i,nxt[i])])
    loops=0; start=monotonic()
    while monotonic()-start<limit:
        if not s.solve():
            result="UNSAT"
            break
        model=set(s.get_model())
        ban=[-e(i,j) for i in range(n) for j in range(n)
             if i!=j and not(i in fixed and j==nxt[i]) and e(i,j) not in model]
        while h.solve(assumptions=ban):
            M=set(h.get_model())
            f=[next(j for j in range(n) if i!=j and e(i,j) in M) for i in range(n)]
            seen=set(); parts=[]
            for i in range(n):
                if i in seen: continue
                C=[]
                while i not in seen:
                    seen.add(i);C.append(i);i=f[i]
                parts.append(C)
            if len(parts)==1:
                assert all(f[i]==nxt[i] for i in fixed)
                add([-e(i,f[i]) for i in range(n) if f[i]!=nxt[i]])
                loops+=1
                break
            for C in parts:
                h.add_clause([-e(i,f[i]) for i in C])
        else:
            result="stuck: no Hamilton exchange preserving compressed gaps"
            break
    else:
        result="budget"
    print((P,Q,I,J,radius),"retained",n,"mandatory jumps",len(fixed),
          "Hamilton blockers",loops,result,"sec",round(monotonic()-start,2),flush=True)
    s.delete();h.delete()

for p,q,i,j in [(3,3,0,0),(3,12,1,6),(6,9,3,5),(10,10,5,5),
                (20,20,10,10),(20,20,0,10),(20,20,1,1),(3,27,2,13)]:
    for r in (1,2):
        test(p,q,i,j,r)
```
