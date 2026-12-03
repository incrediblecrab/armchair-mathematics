```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import comb
from random import Random
from sympy import Matrix

def edge(a,b):
    return (a,b) if a<b else (b,a)

def cross(A,D):
    a,b=A; c,d=D
    return a<c<b<d or c<a<d<b

def path(T,A):
    a,b=A; N=len(T)+3
    def order(i):
        u,v=T[i]
        if not a<u<b: u,v=v,u
        return (u-a)%N+(a-v)%N
    return tuple(sorted((i for i,D in enumerate(T) if cross(A,D)),key=order))

def matrix(T):
    n=len(T); N=n+3; ix={D:i for i,D in enumerate(T)}
    B=[[0]*n for _ in T]
    for a,b,c in combinations(range(N),3):
        S=((a,b),(b,c),(a,c))
        if all(D in ix or D[1]-D[0] in (1,N-1) for D in S):
            for D,F in zip(S,S[1:]+S[:1]):
                if D in ix and F in ix:
                    i,j=ix[D],ix[F]; B[i][j]=1; B[j][i]=-1
    return B

given={
5:(((0,2),(0,6),(2,5),(2,6),(3,5)),(1,4),(4,7)),
6:(((0,2),(0,7),(2,7),(3,6),(3,7),(4,6)),(1,5),(5,8)),
7:(((0,2),(0,3),(3,9),(4,6),(4,8),(4,9),(6,8)),(1,5),(1,7)),
8:(((0,2),(0,4),(0,5),(2,4),(5,10),(6,10),(7,9),(7,10)),(1,8),(3,8)),
9:(((0,6),(0,7),(1,6),(2,5),(2,6),(3,5),(7,9),(7,11),(9,11)),(4,8),(4,10)),
10:(((0,3),(0,10),(0,11),(1,3),(3,9),(3,10),(4,9),(5,8),(5,9),(6,8)),(2,7),(7,12)),
11:(((1,13),(2,13),(3,12),(3,13),(4,9),(4,10),(4,11),(4,12),(5,8),(5,9),(6,8)),(0,8),(2,7))
}

def cases(n):
    N=n+3
    yield ("prior",*given[n])
    # A strip with longer private tails, not just maximal overlap.
    v=list(range(N)); T=[]; k=0
    while len(v)>3:
        i=0 if k%4 in (0,1) else len(v)-1
        T.append(edge(v[i-1],v[(i+1)%len(v)])); v.pop(i); k+=1
    T=tuple(sorted(T)); arcs=[(A,set(path(T,A))) for A in combinations(range(N),2)]
    cand=[]
    for (A,I),(D,J) in combinations(arcs,2):
        s=len(I&J); l=len(I-J); r=len(J-I)
        if not cross(A,D) and s>=2 and min(l,r)>=1:
            cand.append(((len(I|J),min(s,(n+1)//2),min(l,r),s),A,D))
    if cand:
        _,A,D=max(cand); yield "strip",T,A,D
    # Distinct tails of BOTH factors at BOTH ends of the overlap.
    if n>=6:
        for pattern in ((0,1),(0,0,1)):
            T=[(0,2),(2,4),(0,4)]; v=list(range(4,N))+[0]; i=0
            while len(v)>5:
                v.pop(-1 if pattern[i%len(pattern)] else 0)
                T.append(edge(v[0],v[-1])); i+=1
            T.extend((edge(v[0],v[2]),edge(v[2],v[4])))
            yield "fork"+str(pattern),tuple(sorted(T)),edge(1,v[3]),edge(3,v[1])

def mul(F,G):
    H={}
    for x,c in F.items():
        for y,d in G.items():
            z=x+y; H[z]=H.get(z,0)+c*d
    return H

class Geometry:
    def __init__(self,T,A,D):
        self.T=T; self.A=A; self.D=D; n=self.n=len(T); N=n+3
        assert not cross(A,D) and len(set(T))==n and not any(cross(x,y) for x,y in combinations(T,2))
        B=self.B=matrix(T); E=self.E=tuple(1<<(12*i) for i in range(n))
        ix=dict(zip(T,E))
        @lru_cache(None)
        def pt(A):
            a,b=A
            if b-a in (1,N-1): return {0:1}
            if A in ix: return {ix[A]:1}
            i,j=next(s for s in T if cross(A,s))
            H=mul(pt(edge(a,i)),pt(edge(b,j)))
            for x,c in mul(pt(edge(a,j)),pt(edge(b,i))).items(): H[x]=H.get(x,0)+c
            return {x-ix[i,j]:c for x,c in H.items()}
        U,V=self.polys=(pt(A),pt(D)); P,Q=path(T,A),path(T,D)
        S=self.S=tuple(i for i in P if i in Q)
        assert len(S)>=2 and set(P)-set(Q) and set(Q)-set(P)
        if tuple(i for i in Q if i in P)!=S: Q=Q[::-1]
        assert tuple(i for i in Q if i in P)==S
        self.Rs=(P,Q)
        col=self.col=[sum(w*B[i][j] for i,w in enumerate(E)) for j in range(n)]
        for sg in (1,-1):
            gs=[]
            for R,W in zip((P,Q),(U,V)):
                states=[(0,0),(1,col[R[0]])]
                for i,j in zip(R,R[1:]):
                    f=sg*B[i][j]; assert f in (-1,1)
                    states=[(t,x+t*col[j]) for s,x in states for t in (0,1) if f*(t-s)>=0]
                H=Counter(x for _,x in states); g=min(W)-min(H)
                if {x+g:c for x,c in H.items()}!=W: break
                gs.append(g)
            if len(gs)==2: break
        assert len(gs)==2
        self.gs=gs; self.sg=sg
        b=Matrix(B); ns=b.nullspace(); assert len(ns)==n%2
        self.p=None; k=(0,)*n
        if ns:
            z=ns[0]; p=self.p=next(i for i in range(n) if z[i]); z=z/z[p]
            assert all(x in (-1,0,1) for x in z)
            k=tuple(map(int,z))
        self.k=k; active=[i for i in range(n) if i!=self.p]
        inv=b.extract(active,active).inv(); self.dirs=[]
        for j in range(n):
            if k[j]: self.dirs.append(None); continue
            v=[0]*n
            for t,i in enumerate(active):
                x=inv[t,active.index(j)]; assert x.is_Integer; v[i]=int(x)
            assert tuple(b*Matrix(v))==tuple(int(i==j) for i in range(n))
            self.dirs.append(tuple(v))

    def unpack(self,x):
        z=x+2048*sum(self.E)
        return tuple(((z>>(12*i))&4095)-2048 for i in range(self.n))

@lru_cache(None)
def transfers(m):
    return {f:[[int(t>=s)*comb(m-s,max(0,t-s)) if f==1 else (comb(s,t) if t<=s else 0)
                for t in range(m+1)] for s in range(m+1)] for f in (1,-1)}

class Oracle:
    def __init__(self,G,d,e):
        self.G=G; S=G.S; self.de=(d,e); self.tail=[]; self.edges=[]
        self.g=sum(a*b for a,b in zip(G.gs,(d,e)))
        self.cap=tuple(sum(m for m,R in zip((d,e),G.Rs) if i in R) for i in range(G.n))
        for R,m in zip(G.Rs,(d,e)):
            a=R.index(S[0]); b=a+len(S); assert R[a:b]==S
            f=tuple(G.sg*G.B[i][j] for i,j in zip(R,R[1:]))
            self.edges.append(f); self.shared=f[a:b-1]
            self.tail.append((R[:a],R[b:],f[:a],f[b-1:],transfers(m),tuple(comb(m,s) for s in range(m+1))))
        self.weight=lru_cache(2048)(self._weight)

    def alpha(self,h):
        return self.g+sum(x*c for x,c in zip(h,self.G.col))

    def _weight(self,h):
        c=[h[i] for i in self.G.S]; d,e=self.de
        if any(f*(y-x)<0 for x,y,f in zip(c,c[1:],self.shared)): return 0
        left=[]; right=[]; factor=1
        for pre,post,fp,fs,W,init in self.tail:
            if pre:
                factor*=init[h[pre[0]]]
                for i,j,f in zip(pre,pre[1:],fp): factor*=W[f][h[i]][h[j]]
                left.append(W[fp[-1]][h[pre[-1]]])
            else: left.append(init)
            if post:
                for i,j,f in zip(post,post[1:],fs[1:]): factor*=W[f][h[i]][h[j]]
                right.append((W[fs[0]],h[post[0]]))
            else: right.append(None)
            if not factor: return 0
        x=c[0]; lo=max(0,x-e); hi=min(d,x)
        v=[left[0][s]*left[1][x-s] for s in range(lo,hi+1)]
        for y,f in zip(c[1:],self.shared):
            if y==x: continue
            nl=max(0,y-e); nh=min(d,y)
            wd,we=self.tail[0][4][f],self.tail[1][4][f]
            a,b=min(0,x-y),max(0,x-y)
            v=[sum(v[s-lo]*wd[s][t]*we[x-s][y-t]
                   for s in range(max(lo,t+a),min(hi,t+b)+1)) for t in range(nl,nh+1)]
            if not any(v): return 0
            x,lo,hi=y,nl,nh
        ru,rv=right
        if ru: v=[z*ru[0][s][ru[1]] for s,z in enumerate(v,lo)]
        if rv: v=[z*rv[0][x-s][rv[1]] for s,z in enumerate(v,lo)]
        return factor*sum(v)

    def draw(self,rng,mode):
        h=[0]*self.G.n
        for R,m,ed in zip(self.G.Rs,self.de,self.edges):
            def one(m,mode):
                priv=[i for i in range(len(R)) if R[i] not in self.G.S]
                p=rng.choice(priv) if mode in (1,2) else rng.randrange(len(R))
                s=[0]*len(R)
                s[p]=rng.choice((0,m)) if mode==1 else rng.randrange(m+1)
                for step in (1,-1):
                    for i in range(p+step,len(R) if step==1 else -1,step):
                        old=s[i-step]; f=ed[min(i,i-step)]*step
                        l,r=(old,m) if f==1 else (0,old)
                        s[i]=rng.choice((l,r)) if mode==1 and rng.randrange(3) else rng.randint(l,r)
                for i,t in zip(R,s): h[i]+=t
            if mode==3:
                for _ in range(m): one(1,0)
            else: one(m,mode)
        return tuple(h)

    def row(self,h,j):
        G=self.G; v=G.dirs[j]; p=G.p
        ts=range(-h[p],self.cap[p]-h[p]+1) if p is not None else (0,)
        out={}
        for t in ts:
            H=tuple(x+t*y for x,y in zip(h,G.k))
            if v is None:
                if all(0<=x<=m for x,m in zip(H,self.cap)):
                    w=self.weight(H)
                    if w: out.setdefault(0,{})[t]=w
                continue
            lo=hi=None
            for x,m,u in zip(H,self.cap,v):
                if not u:
                    if not 0<=x<=m: break
                    continue
                a,b=(-(x//u),(m-x)//u) if u>0 else (-((m-x)//(-u)),x//(-u))
                lo=a if lo is None else max(lo,a); hi=b if hi is None else min(hi,b)
                if lo>hi: break
            else:
                for q in range(lo,hi+1):
                    w=self.weight(tuple(x+q*u for x,u in zip(H,v)))
                    if w: out.setdefault(q,{})[t]=w
        assert 0 in out
        return out

global_multi=(Fraction(0),None)
for n in range(5,12):
    rng=Random(170007+n); geoms=set(); checks=rows=triples=multi3=tightrows=0
    best=Fraction(0); bestmulti=Fraction(0); shapes=[]; powers_tested=0
    for name,T,A,D in cases(n):
        if (T,A,D) in geoms: continue
        geoms.add((T,A,D)); G=Geometry(T,A,D); U,V=G.polys; UV=mul(U,V)
        shapes.append((name,len(G.S),len(G.Rs[0])-len(G.S),len(G.Rs[1])-len(G.S)))
        small=[(1,1,UV)]
        if len(UV)*len(U)<500000:
            H=mul(UV,U); small.append((2,1,H))
            if n<=7 and len(H)*len(V)<800000: small.append((2,2,mul(H,V)))
        for d,e,F in small:
            O=Oracle(G,d,e)
            bounds=[]
            for j in range(n):
                vals=[[G.unpack(x)[j] for x in W] for W in (U,V)]
                bounds.append((d*min(vals[0])+e*min(vals[1]),d*max(vals[0])+e*max(vals[1])))
            for it in range(7):
                h=O.draw(rng,it%4); a=O.alpha(h); av=G.unpack(a)
                for j,u in enumerate(G.E):
                    lo,hi=bounds[j]
                    ref={q:F[a+q*u] for q in range(lo-av[j],hi-av[j]+1) if a+q*u in F}
                    actual={q:sum(ts.values()) for q,ts in O.row(h,j).items()}
                    assert ref==actual,(n,name,T,A,D,d,e,h,j,ref,actual)
                    checks+=1
            O.weight.cache_clear()
        del small,UV
        powerlist=[(7,7),(13,4),(4,13),(3,7)] if n%2 else [(7,7),(13,4)]
        for d,e in powerlist:
            O=Oracle(G,d,e); powers_tested+=1; seen=set()
            private=set(G.Rs[0])^set(G.Rs[1])
            for it in range(24 if n%2 else 16):
                h=O.draw(rng,it%4); a=O.alpha(h); av=G.unpack(a)
                for j,v in enumerate(G.dirs):
                    if v is None: continue
                    key=(j,a-av[j]*G.E[j])
                    if key in seen: continue
                    seen.add(key); out=O.row(h,j)
                    lo,hi=min(out),max(out)
                    vals=[sum(out.get(q,{}).values()) for q in range(lo,hi+1)]
                    rows+=1; tightrows+=any(h[i] in (0,O.cap[i]) for i in private)
                    if not all(vals):
                        print("GAP",T,A,D,d,e,j+1,av,lo,vals,flush=True); raise SystemExit
                    for q in range(lo+1,hi):
                        l,c,r=vals[q-lo-1:q-lo+2]; triples+=1
                        if c*c<l*r:
                            print("LC",T,A,D,d,e,j+1,G.unpack(a+q*G.E[j]),(l,c,r),lo,vals,flush=True); raise SystemExit
                        ratio=Fraction(l*r,c*c)
                        if ratio>best: best=ratio
                        if all(len(out[z])>=2 for z in (q-1,q,q+1)):
                            multi3+=1
                            if ratio>bestmulti: bestmulti=ratio
                            if ratio>global_multi[0]:
                                witness=(T,A,D,d,e,j+1,G.unpack(a+q*G.E[j]),(l,c,r),
                                         [sorted(out[z].values()) for z in (q-1,q,q+1)])
                                global_multi=(ratio,witness)
            O.weight.cache_clear()
    print("A",n,"(model,overlap,private lengths)",shapes,"Ptolemy comparisons",checks,
          "higher-power products/unique slices/tail-tight slices/triples/all-three-multifiber triples",
          (powers_tested,rows,tightrows,triples,multi3),"max ratios",str(best),str(bestmulti),flush=True)
print("Strongest all-three-multifiber triple:",str(global_multi[0]),global_multi[1],flush=True)
```
