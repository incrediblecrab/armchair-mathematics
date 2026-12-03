```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd
from time import monotonic

# Enumerate all two-sum strata again. Refine each surviving line at every
# exceptional three-sum equality, and also test its generic three-sum pattern.
eye = ((1,0,0),(0,1,0),(0,0,1))
def templates():
    for lens in [(5,1,1),(4,2,1),(3,3,1),(3,2,2)]:
        yield lens,1,tuple((0,(i,int(j==1),int(j==2)))
                           for j,l in enumerate(lens) for i in range(l))
    yield 'cyc4',4,tuple([(i,(0,0,0)) for i in range(4)]+[(0,u) for u in eye])
    yield 'cyc3',3,tuple([(i,(0,0,0)) for i in range(3)]+
                         [(0,eye[0]),(1,eye[0]),(0,eye[1]),(0,eye[2])])

def dot(a,b): return sum(x*y for x,y in zip(a,b))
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
    C=[tuple(int(i==j) for i in range(len(v))) for j in range(len(v))]
    a=v[0]
    for j,b in enumerate(v[1:],1):
        if b:
            g,x,y=eg(a,b)
            c,e=C[0],C[j]
            C[0]=tuple(x*i+y*k for i,k in zip(c,e))
            C[j]=tuple((-b//g)*i+(a//g)*k for i,k in zip(c,e))
            a=g
    if a<0: C[0]=tuple(-x for x in C[0])
    return tuple(C)
@lru_cache(None)
def normals(U):
    if not U: return eye
    if len(U)==3: return ()
    if len(U)==1: return frame(prim(U[0]))[1:]
    (a,b,c),(e,f,g)=U
    return (prim((b*g-c*f,c*e-a*g,a*f-b*e)),)
def key(F):
    q,b,U=F; N=normals(U)
    v=tuple(dot(b,w)%q for w in N); h=gcd(q,*v)
    return N,q//h,tuple(x//h for x in v)
def restrict(q0,D,F):
    q,b,U=F
    return tuple(((c*(q//q0)+dot(v,b))%q,tuple(dot(v,u) for u in U)) for c,v in D)
def sums(q,L,k):
    return {(sum(c for c,_ in xs)%q,tuple(map(sum,zip(*(v for _,v in xs)))))
            for xs in combinations_with_replacement(L,k)}
def eqs(q,S):
    out=set()
    for (a,A),(b,B) in combinations(S,2):
        v=tuple(x-y for x,y in zip(A,B))
        if not any(v): continue
        c=(a-b)%q
        if next(x for x in v if x)<0: v=tuple(-x for x in v); c=(-c)%q
        out.add((c,v))
    return out
def children(q0,F,L):
    q,b,U=F
    for c,v in eqs(q,sums(q,L,2)):
        g=gcd(*v)
        V=tuple(tuple(sum(u[i]*j for u,j in zip(U,col)) for i in range(3))
                for col in frame(v))
        for j in range(g):
            Q=q*g; B=tuple((g*i+(j*q-c)*w)%Q for i,w in zip(b,V[0]))
            h=gcd(Q//q0,*B)
            yield Q//h,tuple(i//h for i in B),V[1:]

def signature(q,L):
    ids={}
    return tuple(tuple(ids.setdefault(((a-b)%q,tuple(x-y for x,y in zip(A,B))),len(ids))
                       for b,B in L) for a,A in L)
@lru_cache(None)
def coarse(R):
    cols=[sum(1<<l for l in row) for row in R]
    P=[(1<<50)-1]*128; M=[1000]*128; anchors={}
    for h in range(1,128):
        b=h&-h; j=b.bit_length()-1
        p=P[h]=P[h^b]&cols[j]
        k=M[h]=p.bit_count()
        if k>=2:
            I=tuple(i for i,l in enumerate(R[j]) if p>>l&1)
            anchors[I]=max(anchors.get(I,0),h.bit_count())
    if M[127]>1: return ()
    eligible={k:[h for h,m in enumerate(M) if m>=k] for k in {len(I) for I in anchors}}
    maybe=[I for I,s in anchors.items()
           if len(I)*len(eligible[len(I)])-(len(I)-1)*(1<<s)>=129]
    if not maybe: return ()
    blocks=[{row[i] for row in R} for i in range(7)]
    ov=[[sum(1<<j for j in range(7) if R[j][i] in blocks[l])
         for l in range(7)] for i in range(7)]
    live=[]
    for I in maybe:
        hs=eligible[len(I)]; total=len(hs)
        for t in range(1,len(I)):
            old=[ov[I[t]][l] for l in I[:t]]
            total+=sum(all(h&~v for v in old) for h in hs)
        if total>=129: live.append((I,total))
    return tuple(live)

raw=defaultdict(set)
def record(n,x):
    v=[(a-x[0])%n for a in x]
    if len(set(v))!=7: return
    g=gcd(n,*v)
    raw[n//g].add(tuple(sorted(a//g for a in v)))
def refine_line(q,L):
    S=sums(q,L,3)
    slopes=[v for _,(v,) in L]
    T=1+3*(max(slopes)-min(slopes))
    x=[a*T+v for a,(v,) in L]
    assert len({sum(t)%(q*T) for t in combinations_with_replacement(x,3)})==len(S)
    record(q*T,x)
    for c,(v,) in eqs(q,S):
        for j in range(v):
            record(q*v,[a*v+s*(j*q-c) for a,(s,) in L])

tic=monotonic()
for name,q0,D in templates():
    root=q0,(0,0,0),eye
    todo=[root]; seen={key(root)}; live=Counter()
    while todo:
        F=todo.pop(); q,b,U=F
        L=restrict(q0,D,F)
        if len(set(L))!=7: continue
        if coarse(signature(q,L)):
            d=len(U); live[d]+=1
            if d==0: record(q,[a for a,_ in L])
            elif d==1: refine_line(q,L)
            else: raise AssertionError(("unrefined dimension",name,F))
        if U:
            for f in children(q0,F,L):
                k=key(f)
                if k not in seen: seen.add(k); todo.append(f)
    print("template",name,"refined live strata",sorted(live.items()),flush=True)

models=[]
for n,ds in sorted(raw.items()):
    units=[u for u in range(1,n) if gcd(u,n)==1]
    while ds:
        D=ds.pop()
        orbit={tuple(sorted(((x-a)*u)%n for x in D)) for a in D for u in units}
        ds.difference_update(orbit)
        models.append((n,min(orbit)))
print("affine models by effective order",sorted(Counter(n for n,_ in models).items()),
      "seconds",round(monotonic()-tic,2),flush=True)

def degree_test(n,D):
    L=tuple((x,()) for x in D)
    pools=coarse(signature(n,L))
    if not pools: return 0,[]
    allp=(1<<n)-1
    columns=[sum(1<<((x-y)%n) for y in D) for x in D]
    P=[allp]*128
    for h in range(1,128):
        b=h&-h
        P[h]=P[h^b]&columns[b.bit_length()-1]
    def rot(p,t):
        t%=n
        return ((p<<t)&allp)|(p>>(n-t))
    seen={}; survivors=[]
    for I,total in pools:
        Sh=[(-D[i])%n for i in I]
        p=sum(1<<s for s in Sh)
        A=min(rot(p,-s) for s in Sh)
        if A in seen:
            assert seen[A]==total
            continue
        seen[A]=total
        hs=[p for p in P if p.bit_count()>=len(I)]
        w=Counter(); prev=0
        for s in Sh:
            for p in hs:
                v=rot(p,s)
                if not v&prev: w[v]+=1
            prev|=1<<s
        assert sum(w.values())==total
        while w:
            new={p:v for p,v in w.items() if sum(z for a,z in w.items() if p&a)>=129}
            if len(new)==len(w): break
            w=new
        if w: survivors.append((A,len(w),sum(w.values())))
    return len(seen),survivors

tested=0; surviving=0; hard=[]
for n,D in sorted(models):
    k,remaining=degree_test(n,D)
    tested+=k; surviving+=len(remaining)
    if remaining:
        hard.append((n,D))
        print("SURVIVOR",n,D,"(normalized anchor,mask classes,pool weight)",
              sorted(remaining),flush=True)
print("TOTAL models",len(models),"distinct anchors passing union bound",tested,
      "after degree",surviving,"shapes remaining",len(hard),
      "seconds",round(monotonic()-tic,2),flush=True)
```
