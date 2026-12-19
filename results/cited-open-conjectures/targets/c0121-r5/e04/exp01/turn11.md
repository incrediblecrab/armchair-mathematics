```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod
from random import Random
from time import monotonic
from sympy import Matrix

def edge(a,b):
    return min(a,b),max(a,b)

def crosses(A,D):
    a,b=A; c,d=D
    return a<c<b<d or c<a<d<b

def mul(F,G):
    H={}
    for x,c in F.items():
        for y,b in G.items():
            z=x+y
            H[z]=H.get(z,0)+c*b
    return H

@lru_cache(None)
def binom(n,k):
    return comb(n,k) if 0<=k<=n else 0

def trans(m,s,t,f):
    return binom(m-s,t-s) if f==1 else binom(s,t)

class Fork:
    def __init__(self,n,word):
        self.n=n; N=n+3; self.E=E=tuple(1<<(12*i) for i in range(n))
        v=list(range(4,N))+[0]; T=[(0,2),(2,4),(0,4)]
        assert len(word)==len(v)-5
        for bit in word:
            v.pop(-1 if bit else 0)
            T.append(edge(v[0],v[-1]))
        T.extend((edge(v[0],v[2]),edge(v[2],v[4])))
        self.T=T=tuple(sorted(T)); self.arcs=(edge(1,v[3]),edge(3,v[1]))
        assert len(set(T))==n and not any(crosses(*p) for p in combinations(T,2))
        assert not crosses(*self.arcs)
        ix={s:i for i,s in enumerate(T)}; B=[[0]*n for _ in T]
        for a,b,c in combinations(range(N),3):
            D=((a,b),(b,c),(a,c))
            if all(s in ix or s[1]-s[0] in (1,N-1) for s in D):
                for s,t in zip(D,D[1:]+D[:1]):
                    if s in ix and t in ix:
                        i,j=ix[s],ix[t]; B[i][j]=1; B[j][i]=-1
        self.col=[sum(u*r[j] for u,r in zip(E,B)) for j in range(n)]
        def path(A):
            a,b=A
            def order(i):
                u,w=T[i]
                if not a<u<b: u,w=w,u
                return (u-a)%N+(a-w)%N
            return tuple(sorted((i for i,s in enumerate(T) if crosses(A,s)),key=order))
        P,Q=map(path,self.arcs)
        if P[1:-1]!=Q[1:-1]: Q=Q[::-1]
        self.S=S=P[1:-1]; assert S==Q[1:-1] and len(S)==n-4
        self.ends=((P[0],Q[0]),(P[-1],Q[-1]))
        @lru_cache(None)
        def pt(A):
            a,b=A
            if b-a in (1,N-1): return {0:1}
            if A in ix: return {E[ix[A]]:1}
            i,j=next(s for s in T if crosses(A,s))
            H=mul(pt(edge(a,i)),pt(edge(b,j)))
            for x,c in mul(pt(edge(a,j)),pt(edge(b,i))).items(): H[x]=H.get(x,0)+c
            return {x-E[ix[i,j]]:c for x,c in H.items()}
        self.U,self.V=map(pt,self.arcs)
        for sg in (-1,1):
            gs=[]
            for R,W in ((P,self.U),(Q,self.V)):
                states=[(0,0),(1,self.col[R[0]])]
                for i,j in zip(R,R[1:]):
                    f=sg*B[i][j]; assert abs(f)==1
                    states=[(t,x+t*self.col[j]) for s,x in states for t in (0,1) if f*(t-s)>=0]
                H=Counter(x for s,x in states); g=min(W)-min(H)
                if {x+g:c for x,c in H.items()}!=W: break
                gs.append(g)
            if len(gs)==2: break
        assert len(gs)==2; self.gs=gs
        self.sign=tuple(sg*B[i][j] for i,j in zip(S,S[1:]))
        self.es=[tuple(sg*B[i][x] for i in pair) for x,pair in zip((S[0],S[-1]),self.ends)]
        assert self.es[0][0]==-self.es[0][1]==-self.es[1][0]==self.es[1][1]
        M=Matrix(B); ns=M.nullspace(); assert len(ns)==1
        k=ns[0]; p=self.p=next(i for i,s in enumerate(k) if s)
        assert all(t/k[p] in (-1,0,1) for t in k); self.k=tuple(int(t/k[p]) for t in k)
        active=[i for i in range(n) if i!=p]; inv=M.extract(active,active).inv()
        assert all(x.is_Integer for x in inv); self.dirs={}
        for j in active:
            if self.k[j]: continue
            u=[0]*n
            for i,s in zip(active,inv[:,active.index(j)]): u[i]=int(s)
            assert tuple(M*Matrix(u))==tuple(int(i==j) for i in range(n))
            self.dirs[j]=tuple(u)

    def decode(self,x):
        x+=2048*sum(self.E)
        return tuple(((x>>(12*i))&4095)-2048 for i in range(self.n))

class Product:
    def __init__(self,G,d,e):
        self.G=G; self.de=(d,e); self.g=d*G.gs[0]+e*G.gs[1]
        cap=[d+e]*G.n
        for i,j in G.ends: cap[i]=d; cap[j]=e
        self.cap=tuple(cap); self.weight=lru_cache(6000)(self.compute)

    def compute(self,H):
        G=self.G; d,e=self.de; h=[H[i] for i in G.S]
        changes=[y-x for x,y in zip(h,h[1:])]
        if any(f*b<0 for f,b in zip(G.sign,changes)): return 0
        lo=[max(0,x-e) for x in h]; hi=[min(d,x) for x in h]
        for end,i in ((0,0),(1,-1)):
            a,b=(H[j] for j in G.ends[end]); f,g=G.es[end]
            if f==1: lo[i]=max(lo[i],a)
            else: hi[i]=min(hi[i],a)
            if g==1: hi[i]=min(hi[i],h[i]-b)
            else: lo[i]=max(lo[i],h[i]-b)
        if lo[-1]>hi[-1]: return 0
        for i in range(len(changes)-1,-1,-1):
            b=changes[i]; lo[i]=max(lo[i],lo[i+1]-max(0,b))
            hi[i]=min(hi[i],hi[i+1]-min(0,b))
            if lo[i]>hi[i]: return 0
        a,b=(H[i] for i in G.ends[0]); f,g=G.es[0]
        v={s:trans(d,a,s,f)*trans(e,b,h[0]-s,g) for s in range(lo[0],hi[0]+1)}
        initial=binom(d,a)*binom(e,b)
        for i,ch in enumerate(changes,1):
            x,y=h[i-1:i+1]; w={}; f=G.sign[i-1]
            for s,k in v.items():
                for t in range(max(lo[i],s+min(0,ch)),min(hi[i],s+max(0,ch))+1):
                    w[t]=w.get(t,0)+k*trans(d,s,t,f)*trans(e,x-s,y-t,f)
            if not w: return 0
            v=w
        a,b=(H[i] for i in G.ends[1]); f,g=G.es[1]
        return initial*sum(k*trans(d,s,a,-f)*trans(e,h[-1]-s,b,-g) for s,k in v.items())

    def draw(self,rng,mode):
        G=self.G; H=[None]*G.n
        for pair,signs in zip(G.ends,G.es):
            for i,f,m in zip(pair,signs,self.de): H[i]=m if f==1 else 0
        paths=[]
        for i,m in zip(G.ends[0],self.de):
            old=H[i]; f=1 if old==0 else -1
            targets=[j for j,s in enumerate(G.sign) if s==f]; changes=[0]*len(G.sign)
            if rng.randrange(2):
                for _ in range(m): changes[rng.choice(targets)]+=f
            else:
                cuts=sorted([0,m]+[rng.randint(0,m) for _ in targets[1:]])
                for j,a,b in zip(targets,cuts,cuts[1:]): changes[j]=(b-a)*f
            path=[old]
            for b in changes: path.append(path[-1]+b)
            paths.append(path)
        # Add a short excursion or relax an extremal private count; the
        # retained explicit pair of paths witnesses feasibility of the anchor.
        if mode in (1,3):
            options=[]
            for z,(val,m) in enumerate(zip(paths,self.de)):
                for i,f in enumerate(G.sign):
                    for j in range(i+1,len(G.sign)):
                        if G.sign[j]==-f and all(0<=a+f<=m for a in val[i+1:j+1]):
                            options.append((z,i,j,f))
            if options:
                z,i,j,f=rng.choice(options)
                for k in range(i+1,j+1): paths[z][k]+=f
        if mode in (2,3):
            for side,z in rng.sample([(s,c) for s in (0,1) for c in (0,1)],2):
                i=G.ends[side][z]; H[i]+= -1 if H[i] else 1
        for i,a,b in zip(G.S,*paths): H[i]=a+b
        H=tuple(H)
        if mode==0:
            forced=prod(factorial(m)//prod(factorial(abs(y-x)) for x,y in zip(val,val[1:]))
                        for m,val in zip(self.de,paths))
            assert forced==self.weight(H)
        return H

    def row(self,H,j):
        G=self.G; u=G.dirs[j]; p=G.p; out=Counter(); pieces=Counter()
        qbound=sum(abs(b)*m for b,m in zip([G.decode(c)[j] for c in G.col],self.cap))
        for t in range(-H[p],self.cap[p]-H[p]+1):
            h=tuple(x+t*y for x,y in zip(H,G.k)); l,r=-qbound,qbound
            for x,v,m in zip(h,u,self.cap):
                if v>0: l=max(l,-(x//v)); r=min(r,(m-x)//v)
                elif v<0: l=max(l,-((m-x)//(-v))); r=min(r,x//(-v))
                elif not 0<=x<=m: break
                if l>r: break
            else:
                for q in range(l,r+1):
                    w=self.weight(tuple(x+q*v for x,v in zip(h,u)))
                    if w: out[q]+=w; pieces[q]+=1
        assert out[0]>0
        return out,pieces

rng=Random(519810); record=None
for n in (7,9,11):
    t0=monotonic(); stats=Counter(); best=Fraction(0); atbase=Fraction(0)
    words={tuple((i//run)%2 for i in range(n-5)) for run in (1,2,3)}
    words.add(tuple(int(i%3==1) for i in range(n-5)))
    for word in sorted(words):
        G=Fork(n,word)
        if len(set(G.sign))!=2: continue
        stats["geometries"]+=1
        small=mul(mul(G.U,G.V),G.U)
        small_bounds=[(min(v),max(v)) for v in zip(*(G.decode(x) for x in small))]
        for d,e,reps in ((2,1,7),(12,12,16),(21,7,16),(7,21,16),(32,32,8)):
            O=Product(G,d,e); seen=set()
            for it in range(reps):
                mode=it%4; H=O.draw(rng,mode)
                if mode==0: stats["forced multinomial checks"]+=1
                a=O.g+sum(x*c for x,c in zip(H,G.col)); av=G.decode(a)
                for j in G.dirs:
                    key=j,a-av[j]*G.E[j]
                    if key in seen: continue
                    seen.add(key); out,pieces=O.row(H,j)
                    if d==2:
                        l,r=small_bounds[j]
                        ref={q:small[a+q*G.E[j]] for q in range(l-av[j],r-av[j]+1) if a+q*G.E[j] in small}
                        assert out==ref
                        stats["Ptolemy rows"]+=1; continue
                    stats["full higher-power rows"]+=1
                    lo,hi=min(out),max(out)
                    if len(out)!=hi-lo+1:
                        print("GAP",n,G.T,G.arcs,d,e,j+1,av,lo,[out[q] for q in range(lo,hi+1)],flush=True)
                        raise SystemExit
                    for q in range(lo+1,hi):
                        l,c,r=out[q-1],out[q],out[q+1]
                        center=G.decode(a+q*G.E[j])
                        if l*r>c*c:
                            print("LC",n,G.T,G.arcs,d,e,j+1,center,(l,c,r),flush=True); raise SystemExit
                        stats["positive triples"]+=1
                        counts=tuple(pieces[q+i] for i in (-1,0,1))
                        if min(counts)>1: stats["three multifiber"]+=1
                        ratio=Fraction(l*r,c*c)
                        if ratio>best: best=ratio
                        if q==0:
                            stats["anchored triples"]+=1
                            if ratio>atbase: atbase=ratio
                            if record is None or ratio>record[0]:
                                record=(ratio,G.T,G.arcs,d,e,j+1,center,H,mode,(l,c,r),counts)
            O.weight.cache_clear()
    print("A",n,dict(stats),"max LR/C^2 full / at anchor",str(best),str(atbase),
          "seconds",round(monotonic()-t0,1),flush=True)
print("Strongest anchored case: quotient, seed, arcs, powers, direction, exponent, generating height, mode, triple, fiber counts",
      record,flush=True)
```
