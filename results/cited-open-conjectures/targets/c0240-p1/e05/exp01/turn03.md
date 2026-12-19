```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import gcd
from time import monotonic

# Standalone: enumerate connected affine flats of the two-sum arrangement
# on the three-parameter torus. No files from previous runs are needed.
E=((1,0,0),(0,1,0),(0,0,1))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def prim(v):
    g=gcd(*v)
    if next(x for x in v if x)<0: g=-g
    return tuple(x//g for x in v)
def eg(a,b):
    if not b: return abs(a),1 if a>=0 else -1,0
    g,x,y=eg(b,a%b)
    return g,y,x-(a//b)*y
@lru_cache(None)
def frame(v):
    d=len(v)
    C=[tuple(int(i==j) for i in range(d)) for j in range(d)]
    a=v[0]
    for j in range(1,d):
        b=v[j]
        if b:
            g,x,y=eg(a,b)
            c,e=C[0],C[j]
            C[0]=tuple(x*i+y*k for i,k in zip(c,e))
            C[j]=tuple((-b//g)*i+(a//g)*k for i,k in zip(c,e))
            a=g
    if a<0: C[0]=tuple(-i for i in C[0])
    return tuple(C)
@lru_cache(None)
def normals(U):
    if not U: return E
    if len(U)==3: return ()
    if len(U)==1: return frame(prim(U[0]))[1:]
    (a,b,c),(e,f,g)=U
    return (prim((b*g-c*f,c*e-a*g,a*f-b*e)),)
def key(F):
    q,b,U=F; N=normals(U)
    v=tuple(dot(b,w)%q for w in N)
    h=gcd(q,*v)
    return N,q//h,tuple(x//h for x in v)
def templates():
    for p,q,r in [(5,1,1),(4,2,1),(3,3,1),(3,2,2)]:
        yield (p,q,r),1,tuple((0,(i,int(j==1),int(j==2)))
                       for j,l in enumerate((p,q,r)) for i in range(l))
    yield 'cyc4',4,tuple([(i,(0,0,0)) for i in range(4)]+[(0,v) for v in E])
    yield 'cyc3',3,tuple([(i,(0,0,0)) for i in range(3)]+
                          [(0,E[0]),(1,E[0]),(0,E[1]),(0,E[2])])
def restrict(q0,D,F):
    q,b,U=F
    return tuple(((c*(q//q0)+dot(v,b))%q,tuple(dot(v,u) for u in U)) for c,v in D)
def eqs(q,L):
    sums={( (a+b)%q,tuple(x+y for x,y in zip(A,B)) )
          for (a,A),(b,B) in combinations_with_replacement(L,2)}
    out=set()
    for (a,A),(b,B) in combinations(sums,2):
        v=tuple(x-y for x,y in zip(A,B))
        if not any(v): continue
        c=(a-b)%q
        if next(x for x in v if x)<0: v=tuple(-x for x in v); c=(-c)%q
        out.add((c,v))
    return out
def children(q0,F,L):
    q,b,U=F
    for c,v in eqs(q,L):
        g=gcd(*v)
        V=tuple(tuple(sum(u[i]*j for u,j in zip(U,col)) for i in range(3))
                for col in frame(v))
        for j in range(g):
            Q=q*g; B=tuple((g*i+(j*q-c)*w)%Q for i,w in zip(b,V[0]))
            h=gcd(Q//q0,*B)
            yield Q//h,tuple(i//h for i in B),V[1:]
def diffs(q,L):
    ids={}
    return tuple(tuple(ids.setdefault(((a-b)%q,tuple(x-y for x,y in zip(A,B))),len(ids))
                       for b,B in L) for a,A in L)
@lru_cache(None)
def coarse(R):
    cols=[sum(1<<l for l in row) for row in R]
    P=[(1<<50)-1]*128
    M=[1000]*128
    anchors={}
    for h in range(1,128):
        b=h&-h; j=b.bit_length()-1
        p=P[h]=P[h^b]&cols[j]
        k=M[h]=p.bit_count()
        if k>=2:
            I=tuple(i for i,l in enumerate(R[j]) if p>>l&1)
            anchors[I]=max(anchors.get(I,0),h.bit_count())
    if M[127]>1: return ()
    Elist={k:[h for h,m in enumerate(M) if m>=k] for k in {len(I) for I in anchors}}
    maybe=[I for I,s in anchors.items()
           if len(I)*len(Elist[len(I)])-(len(I)-1)*(1<<s)>=129]
    if not maybe: return ()
    blocks=[{row[i] for row in R} for i in range(7)]
    ov=[[sum(1<<j for j in range(7) if R[j][i] in blocks[l])
         for l in range(7)] for i in range(7)]
    live=[]
    for I in maybe:
        hs=Elist[len(I)]
        total=len(hs)
        for t in range(1,len(I)):
            old=[ov[I[t]][l] for l in I[:t]]
            total+=sum(all(h&~v for v in old) for h in hs)
        if total>=129: live.append((I,total))
    return tuple(live)
start=monotonic()
for name,q0,D in templates():
    root=(q0,(0,0,0),E)
    todo=[root]; seen={key(root)}
    strata=Counter(); alive=Counter(); orders=Counter(); positive=[]; maxpool=0
    while todo:
        F=todo.pop(); q,b,U=F; d=len(U)
        L=restrict(q0,D,F)
        if len(set(L))!=7: continue
        strata[d]+=1
        pools=coarse(diffs(q,L))
        if pools:
            alive[d]+=1
            maxpool=max(maxpool,max(z for _,z in pools))
            if d: positive.append(key(F))
            else:
                x=L[0][0]
                orders[q//gcd(q,*[(v-x)%q for v,_ in L])]+=1
        if d:
            for f in children(q0,F,L):
                k=key(f)
                if k not in seen:
                    seen.add(k); todo.append(f)
    print(name,"strata",sorted(strata.items()),"live",sorted(alive.items()),
          "live effective orders",sorted(orders.items()),"maxpool",maxpool,
          "positive-dimensional examples",positive[:6],
          "seconds",round(monotonic()-start,2),flush=True)
```


