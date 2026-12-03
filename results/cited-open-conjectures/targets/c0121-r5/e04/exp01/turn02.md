```python
from tempfile import NamedTemporaryFile
from pathlib import Path
import runpy

src = r'''
import runpy, random
from functools import lru_cache
from math import comb
from fractions import Fraction
from sympy import Matrix
from collections import defaultdict
base=runpy.run_path("/home/runner/work/_temp/w/overlap_heights_zgifl2t1.py")
bank,model,units,unpack,mul=(base[k] for k in ("bank","model","units","unpack","mul"))
model=lru_cache(None)(model)

@lru_cache(None)
def lattice(B):
    n=len(B); b=Matrix(B); ns=b.nullspace()
    assert len(ns)==n%2
    if ns:
        z=ns[0]; p=next(i for i in range(n) if z[i])
        z=z/z[p]; assert all(s in (-1,0,1) for s in z)
        k=tuple(map(int,z))
    else:
        p=None; k=(0,)*n
    active=[i for i in range(n) if i!=p]
    inv=b.extract(active,active).inv()
    dirs=[]
    for j in range(n):
        if k[j]:
            dirs.append(None); continue
        v=[0]*n
        for a,i in enumerate(active):
            s=inv[a,active.index(j)]; assert s.is_Integer
            v[i]=int(s)
        assert tuple(b*Matrix(v))==tuple(int(i==j) for i in range(n))
        dirs.append(tuple(v))
    return p,k,dirs

@lru_cache(None)
def transfers(d):
    return {f:[[comb(d-s,t-s) if t>=s else 0 for t in range(d+1)]
               if f==1 else [comb(s,t) if t<=s else 0 for t in range(d+1)]
               for s in range(d+1)] for f in (1,-1)}

class Oracle:
    def __init__(self,T,A,D,d,e):
        B,P,Q,sg,G,U,V=model(T,A,D)
        common=set(P)&set(Q); S=tuple(i for i in P if i in common)
        if tuple(i for i in Q if i in common)!=S: Q=Q[::-1]
        assert tuple(i for i in Q if i in common)==S
        self.n=len(T); self.S=S; self.B=B; self.paths=(P,Q)
        self.d,self.e=d,e
        self.cap=tuple(d*(i in P)+e*(i in Q) for i in range(len(T)))
        self.edges=lambda R:tuple(sg*B[i][j] for i,j in zip(R,R[1:]))
        self.common_edges=self.edges(S)
        self.tails=[]
        for R,m in ((P,d),(Q,e)):
            a=R.index(S[0]); b=a+len(S)
            assert R[a:b]==S
            edge=self.edges(R)
            self.tails.append((R[:a],R[b:],edge[:a],edge[b-1:],transfers(m),tuple(comb(m,s) for s in range(m+1))))
        self.g=d*G[0]+e*G[1]; self.E=units(len(T))
        self.p,self.k,self.dirs=lattice(tuple(map(tuple,B)))
        self.U,self.V=U,V

    def alpha(self,h):
        return self.g+sum(x*sum(a*b for a,b in zip(row,h)) for x,row in zip(self.E,self.B))

    def weight(self,h):
        S=self.S; c=[h[i] for i in S]
        if any(f*(y-x)<0 for x,y,f in zip(c,c[1:],self.common_edges)): return 0
        left=[]; right=[]; factor=1
        for pre,post,ep,es,W,initial in self.tails:
            if pre:
                factor*=initial[h[pre[0]]]
                for i,j,f in zip(pre,pre[1:],ep): factor*=W[f][h[i]][h[j]]
                left.append(W[ep[-1]][h[pre[-1]]])
            else: left.append(initial)
            if post:
                for i,j,f in zip(post,post[1:],es[1:]): factor*=W[f][h[i]][h[j]]
                right.append((W[es[0]],h[post[0]]))
            else: right.append(None)
            if not factor: return 0
        d,e=self.d,self.e; x=c[0]
        lo=max(0,x-e); hi=min(d,x)
        v=[left[0][s]*left[1][x-s] for s in range(lo,hi+1)]
        for y,f in zip(c[1:],self.common_edges):
            if y==x: continue
            nl=max(0,y-e); nh=min(d,y)
            wd,we=self.tails[0][4][f],self.tails[1][4][f]
            a,b=min(0,x-y),max(0,x-y)
            v=[sum(v[s-lo]*wd[s][t]*we[x-s][y-t]
                   for s in range(max(lo,t+a),min(hi,t+b)+1))
               for t in range(nl,nh+1)]
            if not any(v): return 0
            x,lo,hi=y,nl,nh
        ru,rv=right
        if ru: v=[v0*ru[0][s][ru[1]] for s,v0 in enumerate(v,lo)]
        if rv: v=[v0*rv[0][x-s][rv[1]] for s,v0 in enumerate(v,lo)]
        return factor*sum(v)

    def slice(self,h,j):
        # q and t are offsets from h. k[p]=1 and v[p]=0 make the parametrization integral and unique.
        v=self.dirs[j]; p=self.p
        ts=range(-h[p],self.cap[p]-h[p]+1) if p is not None else (0,)
        out=defaultdict(dict)
        for t in ts:
            H=tuple(x+t*y for x,y in zip(h,self.k))
            if v is None:
                if all(0<=x<=m for x,m in zip(H,self.cap)):
                    w=self.weight(H)
                    if w: out[0][t]=w
                continue
            lo=hi=None
            for x,m,u in zip(H,self.cap,v):
                if not u:
                    if not 0<=x<=m: break
                    continue
                a,b=(-(x//u),(m-x)//u) if u>0 else (-((m-x)//(-u)),x//(-u))
                lo=a if lo is None else max(lo,a)
                hi=b if hi is None else min(hi,b)
                if hi<lo: break
            else:
                for q in range(lo,hi+1):
                    w=self.weight(tuple(x+q*u for x,u in zip(H,v)))
                    if w: out[q][t]=w
        assert 0 in out
        return dict(out)

    def draw(self,rng,mode):
        h=[0]*self.n
        for R,m in zip(self.paths,(self.d,self.e)):
            ed=self.edges(R); L=len(R)
            tails=[i for i in range(L) if R[i] not in self.S]
            pivot=rng.choice(tails) if mode in (1,2) else rng.randrange(L)
            s=[None]*L
            s[pivot]=rng.choice((0,m)) if mode==1 else rng.randrange(m+1)
            for step in (1,-1):
                for i in range(pivot+step,L if step==1 else -1,step):
                    old=s[i-step]; f=ed[min(i,i-step)]*step
                    l,r=(old,m) if f==1 else (0,old)
                    s[i]=rng.choice((l,r)) if mode in (1,3) and rng.randrange(3)!=0 else rng.randint(l,r)
            for i,x in zip(R,s): h[i]+=x
        return tuple(h)

def assess(out):
    a,b=min(out),max(out); vals=[sum(out.get(q,{}).values()) for q in range(a,b+1)]
    if not all(vals): return "GAP",a,vals
    best=Fraction(0); loc=None
    for i,(l,c,r) in enumerate(zip(vals,vals[1:],vals[2:]),1):
        frac=Fraction(l*r,c*c)
        if frac>1: return "LC",a+i,(l,c,r)
        if frac>best: best,loc=frac,a+i
    return best,loc,vals
'''
with NamedTemporaryFile(mode="w",suffix=".py",prefix="overlap_fibers_",dir=".",delete=False) as out:
    out.write(src)
    name=str(Path(out.name).resolve())
print("FIBER MODULE",name,flush=True)
m=runpy.run_path(name)
import random,time
for n in range(5,12):
    start=time.monotonic(); rng=random.Random(822320+n)
    checks=multi=large=nontrivial=0; best=0; witness=None
    for T,A,D in m["bank"](n):
        for d,e in ([(1,1),(2,2)] if n<=7 else [(1,1)]):
            o=m["Oracle"](T,A,D,d,e)
            F=m["mul"](o.U,o.V)
            if d==2: F=m["mul"](F,F)
            for i in range(6):
                h=o.draw(rng,i%4); alpha=o.alpha(h)
                for j,u in enumerate(o.E):
                    row=o.slice(h,j)
                    ref={q:F[alpha+q*u] for q in range(-4*(d+e),4*(d+e)+1) if alpha+q*u in F}
                    assert ref=={q:sum(ts.values()) for q,ts in row.items()},(T,A,D,d,e,h,j,ref,row)
                    checks+=1; multi+=sum(len(ts)>1 for ts in row.values())
        for d,e in [(5,5),(8,3)]:
            o=m["Oracle"](T,A,D,d,e)
            for i in range(8):
                h=o.draw(rng,i%4)
                for j,v in enumerate(o.dirs):
                    if v is None: continue
                    out=o.slice(h,j); result=m["assess"](out)
                    if isinstance(result[0],str):
                        print("HIT",T,A,D,d,e,j,m["unpack"](o.alpha(h),n),result,flush=True); raise SystemExit
                    r,loc,vals=result; large+=1; nontrivial+=max(0,len(vals)-2)
                    if r>best:
                        best=r; witness=(T,A,D,d,e,j+1,m["unpack"](o.alpha(h)+loc*o.E[j],n),
                                          vals[loc-min(out)-1:loc-min(out)+2],
                                          [len(out[q]) for q in (loc-1,loc,loc+1)])
    print(n,"Ptolemy row comparisons",checks,"multifiber coefficient occurrences",multi,
          "higher-power sampled rows/triples",large,nontrivial,"max",str(best),witness,
          "seconds",round(time.monotonic()-start,1),flush=True)
```
