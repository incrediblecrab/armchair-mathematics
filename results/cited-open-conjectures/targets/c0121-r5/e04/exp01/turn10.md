```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod
from random import Random
from time import monotonic
from sympy import Matrix

# Force opposite color allocations at the two ends of the overlap.
# At minimum turnover EVERY shared increase belongs to one species, and
# EVERY decrease to the other. Test complete Laurent rows through that
# boundary and through offsets allowing one or two extra color exchanges.
def edge(a,b):
    return min(a,b),max(a,b)

def cross(A,B):
    a,b=A; c,d=B
    return a<c<b<d or c<a<d<b

def mul(F,G):
    H={}
    for x,c in F.items():
        for y,b in G.items():
            z=x+y; H[z]=H.get(z,0)+c*b
    return H

class Fork:
    def __init__(self,n,word):
        N=n+3; T=[(0,2),(2,4),(0,4)]; v=list(range(4,N))+[0]
        for s in word:
            v.pop(-1 if s else 0); T.append(edge(v[0],v[-1]))
        assert len(v)==5
        T+= [edge(v[0],v[2]),edge(v[2],v[4])]
        T=self.T=tuple(sorted(T)); self.A=edge(1,v[3]); self.D=edge(3,v[1])
        assert not cross(self.A,self.D)
        ix={s:i for i,s in enumerate(T)}; self.n=n
        E=self.E=tuple(1<<(12*i) for i in range(n)); B=[[0]*n for _ in T]
        for a,b,c in combinations(range(N),3):
            sides=((a,b),(b,c),(a,c))
            if all(s in ix or s[1]-s[0] in (1,N-1) for s in sides):
                for s,t in zip(sides,sides[1:]+sides[:1]):
                    if s in ix and t in ix:
                        i,j=ix[s],ix[t]; B[i][j]=1; B[j][i]=-1
        self.col=[sum(u*r[j] for u,r in zip(E,B)) for j in range(n)]
        def path(A):
            a,b=A
            def order(i):
                u,w=T[i]
                if not a<u<b: u,w=w,u
                return (u-a)%N+(a-w)%N
            return tuple(sorted((i for i,s in enumerate(T) if cross(A,s)),key=order))
        P,Q=path(self.A),path(self.D)
        if P[1:-1]!=Q[1:-1]: Q=Q[::-1]
        assert P[1:-1]==Q[1:-1] and P[0]!=Q[0] and P[-1]!=Q[-1]
        self.S=P[1:-1]
        self.priv=((P[0],Q[0]),(P[-1],Q[-1]))
        @lru_cache(None)
        def pt(A):
            a,b=A
            if b-a in (1,N-1): return {0:1}
            if A in ix: return {E[ix[A]]:1}
            i,j=next(s for s in T if cross(A,s))
            H=mul(pt(edge(a,i)),pt(edge(b,j)))
            for x,c in mul(pt(edge(a,j)),pt(edge(b,i))).items(): H[x]=H.get(x,0)+c
            return {x-E[ix[i,j]]:c for x,c in H.items()}
        self.U,self.V=pt(self.A),pt(self.D)
        for sg in (-1,1):
            gs=[]
            for R,W in zip((P,Q),(self.U,self.V)):
                states=[(0,0),(1,self.col[R[0]])]
                for i,j in zip(R,R[1:]):
                    f=sg*B[i][j]; assert f in (-1,1)
                    states=[(t,x+t*self.col[j]) for s,x in states for t in (0,1) if f*(t-s)>=0]
                H=Counter(x for _,x in states); g=min(W)-min(H)
                if {x+g:c for x,c in H.items()}!=W: break
                gs.append(g)
            if len(gs)==2: break
        assert len(gs)==2; self.gs=gs
        self.fe=tuple(sg*B[i][j] for i,j in zip(self.S,self.S[1:]))
        self.ends=[tuple(sg*B[i][x] for i in pair)
                   for x,pair in zip((self.S[0],self.S[-1]),self.priv)]
        assert self.ends[0][0]==-self.ends[0][1]==-self.ends[1][0]==self.ends[1][1]
        b=Matrix(B); z=b.nullspace()[0]; p=self.p=next(i for i,s in enumerate(z) if s)
        self.k=tuple(int(s/z[p]) for s in z)
        active=[i for i in range(n) if i!=p]; inv=b.extract(active,active).inv()
        assert all(x.is_Integer for x in inv); self.dirs={}
        for j in active:
            if self.k[j]: continue
            u=[0]*n
            for i,s in zip(active,inv[:,active.index(j)]): u[i]=int(s)
            self.dirs[j]=tuple(u)

    def decode(self,x):
        x+=2048*sum(self.E)
        return tuple(((x>>(12*i))&4095)-2048 for i in range(self.n))

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def transfer(m,s,t,f):
    return C(m-s,t-s) if f==1 else C(s,t)

class Experiment:
    def __init__(self,G,d,e):
        self.G=G; self.de=(d,e); self.g=d*G.gs[0]+e*G.gs[1]
        cap=[d+e]*G.n
        for i,j in G.priv: cap[i]=d; cap[j]=e
        self.cap=tuple(cap)
        self.weight=lru_cache(12000)(self._weight)

    def endpoint(self,H,x,side):
        G=self.G; d,e=self.de; l=max(0,x-e); r=min(d,x)
        for species,(i,f) in enumerate(zip(G.priv[side],G.ends[side])):
            a=H[i]
            if species==0:
                if f==1: l=max(l,a)
                else: r=min(r,a)
            else:
                if f==1: r=min(r,x-a)
                else: l=max(l,x-a)
        return l,r

    def _weight(self,H):
        G=self.G; d,e=self.de; h=[H[i] for i in G.S]
        if any(f*(y-x)<0 for x,y,f in zip(h,h[1:],G.fe)): return 0
        lo=[max(0,x-e) for x in h]; hi=[min(d,x) for x in h]
        lo[0],hi[0]=self.endpoint(H,h[0],0); lo[-1],hi[-1]=self.endpoint(H,h[-1],1)
        if lo[-1]>hi[-1]: return 0
        for i in range(len(h)-2,-1,-1):
            change=h[i+1]-h[i]
            lo[i]=max(lo[i],lo[i+1]-max(0,change))
            hi[i]=min(hi[i],hi[i+1]-min(0,change))
            if lo[i]>hi[i]: return 0
        a,b=(H[i] for i in G.priv[0]); f,g=G.ends[0]
        v={s:C(d,a)*C(e,b)*transfer(d,a,s,f)*transfer(e,b,h[0]-s,g)
           for s in range(lo[0],hi[0]+1)}
        for i,(x,y,f) in enumerate(zip(h,h[1:],G.fe),1):
            w={}; ch=y-x
            for s,k in v.items():
                for t in range(max(lo[i],s+min(0,ch)),min(hi[i],s+max(0,ch))+1):
                    w[t]=w.get(t,0)+k*transfer(d,s,t,f)*transfer(e,x-s,y-t,f)
            if not w: return 0
            v=w
        a,b=(H[i] for i in G.priv[1]); f,g=G.ends[1]
        return sum(k*transfer(d,s,a,-f)*transfer(e,h[-1]-s,b,-g) for s,k in v.items())

    def draw(self,rng,extra):
        G=self.G; d,e=self.de; m=d+e; H=[None]*G.n
        # The incoming private constraints force opposite pure colors at each end.
        for pair,signs in zip(G.priv,G.ends):
            for i,f,v in zip(pair,signs,(d,e)): H[i]=v if f==1 else 0
        first=[H[i] for i in G.priv[0]]; paths=[]
        for old,m0 in zip(first,(d,e)):
            direction=1 if old==0 else -1
            targets=[i for i,f in enumerate(G.fe) if f==direction]
            adds=[0]*len(G.fe)
            if rng.randrange(2):
                cuts=sorted([0,m0]+[rng.randint(0,m0) for _ in targets[1:]])
                for i,s,t in zip(targets,cuts,cuts[1:]): adds[i]=(t-s)*direction
            else:
                for _ in range(m0): adds[rng.choice(targets)]+=direction
            val=[old]
            for a in adds: val.append(val[-1]+a)
            paths.append(val)
        for _ in range(extra):
            options=[]
            for z,(val,m0) in enumerate(zip(paths,(d,e))):
                for i,f in enumerate(G.fe):
                    for j in range(i+1,len(G.fe)):
                        if G.fe[j]==-f and all(0<=a+f<=m0 for a in val[i+1:j+1]):
                            options.append((z,i,j,f))
            if not options: break
            z,i,j,f=rng.choice(options)
            for k in range(i+1,j+1): paths[z][k]+=f
        for i,a,b in zip(G.S,*paths): H[i]=a+b
        if not extra:
            w=prod(factorial(m0)//prod(factorial(abs(y-x)) for x,y in zip(val,val[1:]))
                   for m0,val in zip((d,e),paths))
            assert w==self.weight(tuple(H)),(G.T,H,paths,w,self.weight(tuple(H)))
        return tuple(H)

    def row(self,H,j):
        G=self.G; u=G.dirs[j]; p=G.p; out=Counter(); pieces=Counter()
        for t in range(-H[p],self.cap[p]-H[p]+1):
            h=tuple(x+t*y for x,y in zip(H,G.k)); l=-256; r=256
            for x,v,m in zip(h,u,self.cap):
                if v>0: l=max(l,-(x//v)); r=min(r,(m-x)//v)
                elif v<0: l=max(l,-((m-x)//(-v))); r=min(r,x//(-v))
                elif not 0<=x<=m: break
                if l>r: break
            else:
                assert l>-256 and r<256
                for q in range(l,r+1):
                    w=self.weight(tuple(x+q*v for x,v in zip(h,u)))
                    if w: out[q]+=w; pieces[q]+=1
        assert out[0]>0
        return out,pieces

rng=Random(519810)
winner=(Fraction(0),None)
for n in (7,9,11):
    t0=monotonic(); stats=Counter(); best=Fraction(0); atbase=Fraction(0)
    words={tuple((i//run)%2 for i in range(n-6)) for run in (1,2,3)}
    words|={tuple((i+1)%3==0 for i in range(n-6))}
    for word in sorted(words):
        G=Fork(n,word)
        if len(set(G.fe))<2: continue
        stats["geometries"]+=1
        for d,e,reps in ((2,1,6),(12,12,24),(21,7,24),(7,21,24),(32,32,12)):
            O=Experiment(G,d,e); seen=set()
            if d==2: F=mul(mul(G.U,G.V),G.U)
            for it in range(reps):
                extra=it%3; H=O.draw(rng,extra)
                a=O.g+sum(x*c for x,c in zip(H,G.col)); av=G.decode(a)
                if extra==0: stats["multinomial checks"]+=1
                for j,u in G.dirs.items():
                    key=j,a-av[j]*G.E[j]
                    if key in seen: continue
                    seen.add(key); out,pieces=O.row(H,j)
                    if d==2:
                        ref={q:F[a+q*G.E[j]] for q in range(-20,21) if a+q*G.E[j] in F}
                        assert out==ref
                        stats["Ptolemy rows"]+=1; continue
                    stats["full rows"]+=1
                    lo,hi=min(out),max(out)
                    if len(out)!=hi-lo+1:
                        print("GAP",n,G.T,G.A,G.D,d,e,j+1,av,lo,[out[q] for q in range(lo,hi+1)],flush=True); raise SystemExit
                    for q in range(lo+1,hi):
                        l,c,r=out[q-1],out[q],out[q+1]
                        if l*r>c*c:
                            print("LC",n,G.T,G.A,G.D,d,e,j+1,G.decode(a+q*G.E[j]),(l,c,r),flush=True); raise SystemExit
                        stats["positive triples"]+=1
                        if min(pieces[q-1],pieces[q],pieces[q+1])>1: stats["three multifiber"]+=1
                        ratio=Fraction(l*r,c*c)
                        if ratio>best: best=ratio
                        if q==0:
                            stats["anchored triples"]+=1
                            if ratio>atbase: atbase=ratio
                            if ratio>winner[0]:
                                winner=(ratio,(G.T,G.A,G.D,d,e,j+1,av,H,extra,(l,c,r),
                                               [pieces[q0] for q0 in (-1,0,1)]))
            O.weight.cache_clear()
    print("A",n,dict(stats),"max LR/C^2 full / at forced-swap anchor",str(best),str(atbase),
          "seconds",round(monotonic()-t0,1),flush=True)
print("Strongest anchored case: quotient, seed, arcs, powers, direction, exponent, generating height, added excursions, triple, fiber counts",
      str(winner[0]),winner[1],flush=True)
```
