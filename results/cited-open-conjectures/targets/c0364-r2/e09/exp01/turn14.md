```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd
from time import monotonic
import base64, zlib
from pysat.solvers import Solver

# Independent finite SAT audit: no slack boxes, LP, SMT, or bound on boundary size.
packed=r"""c-jrk!Al!K7>059-VZX8Wd{)&q$YbR9*XWk(#39f=jfpak)VO5$)Iaobj=RIZnkDRGyi(MKl~m_17(5oKt-T3kW!>HDMP9!Wl1?wp5}oTftG<*fwU%VNcW^IX-7?<O`tZAF=To&mW-z^&@NElQ}3wvv=3x0Sx45BbL2dEkFNn|0p|g!LaLD(q&-rL)MFa(Eg)0KG%|y%N9K@ud=JPKat)Isx5yoGk3yl)=nE7Ug+t*{DwGCgkJ6%aC_U61Y5}!`T0u2X8>kklgW5suaT{<KFxQwH%zMloeg!N(E(<Iy77oh~e~G2V(qUz=>ans|Ip_v@1Kr^zz%*zq8jpU1jm5^JHE4UZ7OjWb!R*m@=p4F_W`~`_&cp7pci4L#8UE~ftaxHM$vJ5_Y5COfS;1!|pU?Sx&*^tgYffKyTJWXfACAjgF5g+LSv~Vl$JZO4dA@D=ZpC*k&tG`)kM$GlS6&-_GF&%YxBP6ldFR)DFnS#vmxJSG@Od&A{}^1X2ba&{D2Pv5eDY#cicup@f*5CFoQp{(l0+m^k<=o27hjY}*W#iR7dtVXif^|fdlvax6l+n=#Pyq)b)pKQt`B5#AnSvq8V<+9;d&U4hVh@_=pmACk^C1W+o-;ZuHK{SI=cQFy;ae+j^kMz|Bfd&@y$~_dyw)-$`dIoDIeuwA`feMRLPUAeB2%;)lsz_UECk1_b1iW<mTb@^8P>1)~bj"""
ps=list(zip(*[iter(zlib.decompress(base64.b85decode(packed)))]*3))
P=[(i,j) for i in range(9) for j in range(9-i)]
I=[p for p in P if min(*p,8-sum(p))>0]
V=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
E={}; rh=[]
for p in P:
    ring=[(p[0]+x,p[1]+y) for x,y in V]
    for k,q in enumerate(ring[:3]):
        x,y=ring[k-1],ring[k+1]
        if all(v in P for v in (q,x,y)):
            E[p,q]=E[q,p]=len(rh)
            rh.append((p,q,x,y))
def edges(p): return [E.get((p,(p[0]+x,p[1]+y))) for x,y in V]
paths=[[(t,0) for t in range(9)],[(8-t,t) for t in range(9)],[(0,8-t) for t in range(9)]]
bd=[[tuple(j for j in edges(p) if j is not None) for p in path[1:-1]] for path in paths]
eq=[]
for p in I:
    e=edges(p)
    eq.extend(((e[k],e[(k+1)%6]),(e[k+3],e[(k+4)%6])) for k in range(3))
def forced(pat):
    S={e for m,B in zip(pat,bd) for j,Z in enumerate(B) if not m>>j&1 for e in Z}
    while True:
        n=len(S)
        for a,b in eq:
            if set(a)<=S: S.update(b)
            if set(b)<=S: S.update(a)
        if len(S)==n: return S
def kernel(S):
    H={p:[int(p==t) for t in I] for p in P}
    def row(r):
        a,b,c,d=map(H.__getitem__,r)
        return tuple(x+y-z-w for x,y,z,w in zip(a,b,c,d))
    for j in sorted(S):
        v=list(row(rh[j]))
        while sum(t!=0 for t in v)>1:
            k=min((i for i,t in enumerate(v) if t),key=lambda i:abs(v[i]))
            for i,t in enumerate(v):
                if i!=k and t:
                    q=t//v[k]
                    if q:
                        v[i]-=q*v[k]
                        for h in H.values(): h[i]-=q*h[k]
        if any(v):
            k=next(i for i,t in enumerate(v) if t)
            for h in H.values(): h.pop(k)
    assert len(H[P[0]])==3
    return tuple(row(r) for r in rh)
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def neg(a): return tuple(-t for t in a)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def det(a,b,c): return dot(cross(a,b),c)
Z=(0,0,0)
@lru_cache(None)
def graver(F):
    rays=set()
    for a,b in combinations(F,2):
        r=cross(a,b); d=gcd(*r)
        if d:
            r=tuple(t//d for t in r)
            rays.add(max(r,neg(r)))
    B=[max(max(L),sum(sorted(L,reverse=True)[:3])-1) for i in range(3) for L in [[abs(r[i]) for r in rays]]]
    cand=[]
    for v in product(*(range(-b,b+1) for b in B)):
        if v<=Z or gcd(*v)!=1: continue
        w=tuple(dot(a,v) for a in F)
        cand.append((sum(map(abs,w)),v,w))
    atoms=[]; images=[]
    for _,v,w in sorted(cand):
        if any(all(0<=a<=b if b>=0 else b<=a<=0 for a,b in zip(u,w)) for u in images): continue
        atoms.extend([v,neg(v)]); images.extend([w,neg(w)])
    return tuple(atoms)
@lru_cache(None)
def triples(F):
    G=graver(tuple(sorted({max(a,neg(a)) for a in F})))
    triples=set()
    for u,v in combinations(G,2):
        a,b,c=sorted([Z,u,v]); triples.add((sub(b,a),sub(c,a)))
    @lru_cache(None)
    def dem(x): return tuple(max(0,-dot(a,x)) for a in F)
    options=[]
    for u,v in triples:
        t=tuple(map(max,zip(dem(u),dem(v))))
        points={Z,u,v}
        ext={add(x,g) for x,g in product(points,G)}-points
        clauses={tuple((i,k) for i,(l,k) in enumerate(zip(t,dem(x))) if k>l) for x in ext}
        if () not in clauses: options.append((t,clauses))
    return len(triples),options
@lru_cache(None)
def circuits(F):
    out=[]
    for i,j in combinations(range(len(F)),2):
        a,b=F[i],F[j]
        if cross(a,b)==Z and dot(a,b)<0: out.append((i,j))
    for i,j,k in combinations(range(len(F)),3):
        a,b,c=F[i],F[j],F[k]; n=cross(a,b)
        if not dot(c,n) and dot(cross(b,c),n)>0 and dot(cross(c,a),n)>0:
            out.append((i,j,k))
    for ix in combinations(range(len(F)),4):
        rows=[F[i] for i in ix]
        w=[(-1)**i*det(*(rows[:i]+rows[i+1:])) for i in range(4)]
        if min(w)>0 or max(w)<0: out.append(ix)
    return out

@lru_cache(None)
def balance_clauses(K):
    # W(i,k) means original nonnegative integer slack s_i >= k.
    # Encode equality of the two sums clipped at K. Every true equality
    # satisfies this even if some slack is arbitrarily larger than K.
    W=lambda i,k: i*K+k
    L=[[-W(i,k+1),W(i,k)] for i in range(len(rh)) for k in range(1,K)]
    for a,b in eq:
        for (x,y),(z,w) in ((a,b),(b,a)):
            for k in range(1,K+1):
                for i in range(k+1):
                    head=([-W(x,i)] if i else [])+([-W(y,k-i)] if i<k else [])
                    for j in range(k):
                        L.append(head+[W(z,j+1),W(w,k-j)])
    return L

def audit(p,S,R,F,K):
    W=lambda i,k: i*K+k
    M=lambda i,k: W(i+len(rh),k)
    L=[[-W(i,1)] for i in S]
    for side,m in zip(bd,p):
        for j,g in enumerate(side):
            if m>>j&1: L.append([W(i,1) for i in g])
    for i,a in enumerate(F):
        inds=[j for j,r in enumerate(R) if r==a]
        for k in range(1,K+1):
            L.extend([[-M(i,k),W(j,k)] for j in inds])
            L.append([M(i,k)]+[-W(j,k) for j in inds])
    # At a full-dimensional anchor, the zero-slack normals cannot contain
    # a positive linear dependence: a displacement to an interior point
    # has positive scalar product with every such normal.
    L.extend([M(i,1) for i in C] for C in circuits(F))
    nt,opts=triples(F)
    start=(len(rh)+len(F))*K+1
    for j,(t,clauses) in enumerate(opts):
        v=start+j
        L.extend([[-v,M(i,min(K,k))] for i,k in enumerate(t) if k])
        for c in clauses:
            if all(k<=K for _,k in c):
                L.append([-v]+[-M(i,k) for i,k in c])
    L.append(list(range(start,start+len(opts))))
    with Solver(name='g4',bootstrap_with=balance_clauses(K)) as solver:
        solver.append_formula(L)
        return solver.solve()
pending=[]; total=abstract=0
for p in ps:
    S=forced(p); R=kernel(S); F=tuple(sorted(set(R)-{Z}))
    nt,opts=triples(F)
    total+=nt; abstract+=len(opts)
    pending.append((p,S,R,F))
print("patterns",len(pending),"translated triples",total,"not immediately containing a fourth",abstract,flush=True)
start=monotonic()
for K in (1,2,3,4,6,8):
    old=len(pending)
    pending=[q for q in pending if audit(*q,K)]
    print("truncation",K,"newly UNSAT",old-len(pending),"remaining",len(pending),"seconds",round(monotonic()-start,1),flush=True)
    if not pending or monotonic()-start>235: break
if pending: print("remaining representatives:",[p for p,S,R,F in pending])
```
