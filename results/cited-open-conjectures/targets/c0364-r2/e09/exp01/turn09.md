```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd
import base64, zlib, time

data=r"""c-jrk!Al!K7>059-VZX8Wd{)&q$YbR9*XWk(#39f=jfpak)VO5$)Iaobj=RIZnkDRGyi(MKl~m_17(5oKt-T3kW!>HDMP9!Wl1?wp5}oTftG<*fwU%VNcW^IX-7?<O`tZAF=To&mW-z^&@NElQ}3wvv=3x0Sx45BbL2dEkFNn|0p|g!LaLD(q&-rL)MFa(Eg)0KG%|y%N9K@ud=JPKat)Isx5yoGk3yl)=nE7Ug+t*{DwGCgkJ6%aC_U61Y5}!`T0u2X8>kklgW5suaT{<KFxQwH%zMloeg!N(E(<Iy77oh~e~G2V(qUz=>ans|Ip_v@1Kr^zz%*zq8jpU1jm5^JHE4UZ7OjWb!R*m@=p4F_W`~`_&cp7pci4L#8UE~ftaxHM$vJ5_Y5COfS;1!|pU?Sx&*^tgYffKyTJWXfACAjgF5g+LSv~Vl$JZO4dA@D=ZpC*k&tG`)kM$GlS6&-_GF&%YxBP6ldFR)DFnS#vmxJSG@Od&A{}^1X2ba&{D2Pv5eDY#cicup@f*5CFoQp{(l0+m^k<=o27hjY}*W#iR7dtVXif^|fdlvax6l+n=#Pyq)b)pKQt`B5#AnSvq8V<+9;d&U4hVh@_=pmACk^C1W+o-;ZuHK{SI=cQFy;ae+j^kMz|Bfd&@y$~_dyw)-$`dIoDIeuwA`feMRLPUAeB2%;)lsz_UECk1_b1iW<mTb@^8P>1)~bj"""
raw=zlib.decompress(base64.b85decode(data))
patterns=list(zip(*[iter(raw)]*3))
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
    es=edges(p)
    for k in range(3): eq.append(((es[k],es[(k+1)%6]),(es[(k+3)%6],es[(k+4)%6])))
def forced(pat):
    S={e for m,B in zip(pat,bd) for j,Z in enumerate(B) if not m>>j&1 for e in Z}
    while True:
        n=len(S)
        for a,b in eq:
            if all(j in S for j in a): S.update(b)
            if all(j in S for j in b): S.update(a)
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
                if i==k or not t: continue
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
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def neg(a): return tuple(-t for t in a)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
Z=(0,0,0)
@lru_cache(None)
def graver(F):
    rays=set()
    for a,b in combinations(F,2):
        r=cross(a,b); d=gcd(*r)
        if d: rays.add(tuple(t//d for t in r))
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
    return tuple(sorted(atoms))

def le(a,b): return all(x<=y for x,y in zip(a,b))
@lru_cache(None)
def can_open(A,u):
    if not A: return True
    assert all(dot(a,u)==0 for a in A)
    if all(cross(A[0],a)==Z for a in A): return all(dot(A[0],a)>0 for a in A)
    opened=set()
    for a in A:
        t=cross(a,u)
        w=[dot(b,t) for b in A]
        if min(w)>=0 or max(w)<=0: opened.update(i for i,v in enumerate(w) if v)
    return len(opened)==len(A)
inf=126
def boxes(F):
    G=graver(tuple(sorted({max(a,neg(a)) for a in F})))
    triples=set()
    for u,v in combinations(G,2):
        a,b,c=sorted([Z,u,v]); triples.add((sub(b,a),sub(c,a)))
    @lru_cache(None)
    def demand(x): return tuple(max(0,-dot(a,x)) for a in F)
    hist=Counter(); out=[]
    for u,v in sorted(triples):
        t=tuple(map(max,zip(demand(u),demand(v))))
        points={Z,u,v}
        ext={add(x,g) for x,g in product(points,G)}-points
        ds={tuple(max(0,a-b) for a,b in zip(demand(x),t)) for x in ext}
        if (0,)*len(F) in ds: hist['unavoidable fourth']+=1; continue
        e_min=[]
        for e in sorted(ds,key=sum):
            if not any(le(z,e) for z in e_min): e_min.append(e)
        # Complement of the upward orthants e+N^F is a union of boxes.
        U=[(inf,)*len(F)]
        for e in sorted(e_min,key=lambda e:(sum(x!=0 for x in e),sum(e),e)):
            new=set()
            for b in U:
                if not le(e,b): new.add(b); continue
                for i,x in enumerate(e):
                    if x: new.add(b[:i]+(x-1,)+b[i+1:])
            U=[]
            for b in sorted(new,key=sum,reverse=True):
                if not any(le(b,c) for c in U): U.append(b)
        common=[i for i,a in enumerate(F) if dot(a,u)==dot(a,v)==0]
        before=len(out)
        for b in U:
            A=tuple(F[i] for i in common if b[i]==t[i]==0)
            if can_open(A,u):
                out.append((u,v,t,tuple(inf if y==inf else x+y for x,y in zip(t,b))))
        hist['maximal boxes']+=len(U)
        hist['full dim boxes']+=len(out)-before
        hist['possible abstract triple' if len(out)>before else 'dimension obstruction']+=1
    return hist,out

group=defaultdict(list)
for pat in patterns:
    R=kernel(forced(pat))
    group[tuple(sorted(set(R)-{Z}))].append(pat)
print("distinct oriented normal systems",len(group),flush=True)
start=time.monotonic(); total=Counter(); examples=[]; mult=Counter()
for j,(F,ps) in enumerate(group.items()):
    hist,out=boxes(F)
    total.update({k:v*len(ps) for k,v in hist.items()})
    mult[len(out)]+=len(ps)
    if out and len(examples)<2: examples.append((ps[0],F,out[0]))
    if (j+1)%30==0: print(j+1,"systems",round(time.monotonic()-start,1),"sec",flush=True)
print("across all patterns",dict(total),"full-dimension boxes per pattern",sorted(mult.items()))
print("examples (pattern, forms, (u,v,lower,upper)); 126 means unbounded:",examples)
```
