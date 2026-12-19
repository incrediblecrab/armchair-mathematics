```python
from pathlib import Path
src = r'''
from itertools import combinations, product
from collections import Counter, defaultdict
from math import prod
from time import monotonic
import numpy as np
from pysat.solvers import Solver

def ed(u,v): return tuple(sorted((u,v)))
def sides(f): return [ed(v,f[(i+1)%len(f)]) for i,v in enumerate(f)]
def split(w,e):
    i,=[i for i,x in enumerate(sides(w)) if x==e]
    return w[i+1:]+w[:i+1]

class Family:
    def __init__(self,shapes,depth):
        self.K=shapes
        F=[(2,3,6)]; groups=[]; n=7
        self.m=(1,4,5); self.e=(2,3,6)
        for i,K in enumerate(shapes):
            j=(i+1)%3; a=(0,self.m[i],self.e[i],self.e[j],self.m[j])
            start=len(F)
            if K is None: F.append(a)
            else:
                assert len(K)==5 and sum(K)==5 and all(0<=d<=4 for d in K)
                b=list(range(n,n+5)); hub=n+5; n+=6; t=0
                for z,d in enumerate(K):
                    for l in range(d): F.append((a[z],b[(t+l)%5],b[(t+l+1)%5]))
                    t+=d; F.append((a[z],a[(z+1)%5],b[t%5]))
                F.extend((hub,b[z],b[(z+1)%5]) for z in range(5))
            groups.append(set(range(start,len(F))))
        self.F=F; self.n=n
        inc=defaultdict(list); links=[defaultdict(set) for v in range(n)]
        for j,f in enumerate(F):
            assert len(set(f))==len(f)
            for i,(v,e) in enumerate(zip(f,sides(f))):
                inc[e].append(j)
                x,y=f[i-1],f[(i+1)%len(f)]
                links[v][x].add(y); links[v][y].add(x)
        dual=[{} for f in F]
        for e,ls in inc.items():
            i,j=ls; assert i!=j and j not in dual[i]
            dual[i][j]=dual[j][i]=e
        for L in links:
            assert all(len(s)==2 for s in L.values())
            seen=set(); stack=[min(L)]
            while stack:
                v=stack.pop()
                if v not in seen: seen.add(v); stack.extend(L[v]-seen)
            assert len(seen)==len(L)
        assert n-len(inc)+len(F)==2
        self.inc=dict(inc); self.P=[]
        for group in groups:
            paths=[]
            def rec(i,es,js):
                if es:
                    # Build the boundary-walk detour replacing this side of face 0.
                    w=F[js[0]]
                    for e,j in zip(es[1:],js[1:]):
                        a=split(w,e); b=split(F[j],e)
                        if a[-1]!=b[0]: b=b[::-1]
                        assert (a[-1],a[0])==(b[0],b[-1])
                        w=a+b[1:-1]
                    cnt=Counter(e for j in js for e in sides(F[j]))
                    for e in es[1:]: cnt[e]-=2
                    assert +cnt==Counter(sides(w))
                    paths.append((es,js,split(w,es[0])))
                if len(es)<depth:
                    for j,e in dual[i].items():
                        if j in group and j not in js: rec(j,es+(e,),js+(j,))
            rec(0,(),()); self.P.append(paths)
        self.dims=tuple(map(len,self.P)); self.N=N=prod(self.dims)
        self.full=full=(1<<N)-1
        self.E={e:full for e in inc}; self.L=[full]*len(F); self.L[0]=0
        for i,paths in enumerate(self.P):
            stride=prod(self.dims[i+1:])
            unit=((1<<stride)-1)*(full//((1<<(stride*len(paths)))-1))
            for j,(es,js,_) in enumerate(paths):
                pat=unit<<(j*stride)
                for e in es: self.E[e]&=~pat
                for f in js: self.L[f]&=~pat
        self.nb=[[] for v in range(n)]
        for (u,v),alive in self.E.items():
            self.nb[u].append((v,alive)); self.nb[v].append((u,alive))
        self.dg=[]
        for ns in self.nb:
            one=two=three=0
            for _,x in ns:
                three|=two&x; two|=one&x; one|=x
            self.dg.append((two,three))
        self.perms=[]
        if all(K==(1,)*5 for K in shapes):
            coords=np.indices(self.dims,dtype=np.int32).reshape(3,-1)
            for sign,offset in product((1,-1),range(3)):
                if (sign,offset)==(1,0): continue
                im={0:0}; target=[]
                for i in range(3):
                    g=(sign*i+offset)%3; j=(g-(sign<0))%3; target.append(j)
                    im[self.e[i]]=self.e[g]; im[self.m[i]]=self.m[g]
                    for z in range(5):
                        im[7+6*i+z]=7+6*j+((z if sign==1 else 1-z)%5)
                    im[12+6*i]=12+6*j
                assert {tuple(sorted(im[v] for v in f)) for f in F}=={tuple(sorted(f)) for f in F}
                tr=[None]*3
                for i,j in enumerate(target):
                    lookup={frozenset(es):k for k,(es,_,_) in enumerate(self.P[j])}
                    perm=[lookup[frozenset(ed(im[a],im[b]) for a,b in es)] for es,_,_ in self.P[i]]
                    tr[j]=np.array(perm,dtype=np.int32)[coords[i]]
                self.perms.append(np.ravel_multi_index(tr,self.dims).astype(np.int32))
    def orbit(self,x):
        if not self.perms: return x
        b=np.unpackbits(np.frombuffer(x.to_bytes((self.N+7)//8,'little'),dtype=np.uint8),
                        bitorder='little')[:self.N]
        c=b.copy()
        for p in self.perms: c|=b[p]
        return int.from_bytes(np.packbits(c,bitorder='little').tobytes(),'little')
    def at(self,z):
        ijk=np.unravel_index(z,self.dims); D=set(); opened={0}; detours={}
        for paths,i in zip(self.P,ijk):
            es,js,walk=paths[i]
            D.update(es); opened.update(js); detours[es[0]]=walk
        outer=[]
        for i,u in enumerate(self.F[0]):
            v=self.F[0][(i+1)%3]; w=detours[ed(u,v)]
            if w[0]!=u: w=w[::-1]
            assert (w[0],w[-1])==(u,v)
            outer.extend(w[:-1])
        ids=[j for j in range(len(self.F)) if j not in opened]
        assert all(len(self.F[j])==3 for j in ids)
        cnt=Counter(e for f in [self.F[j] for j in ids]+[outer] for e in sides(f))
        assert set(cnt)==set(self.inc)-D and set(cnt.values())=={2}
        ns=[[v for v,_ in row if ed(v,u) not in D] for u,row in enumerate(self.nb)]
        assert self.n-len(cnt)+len(ids)+1==2
        return ns,ids,outer,sorted(D)
    def defects(self,w):
        B=[]
        for ns,(d2,d3) in zip(self.nb,self.dg):
            cs=[0]*4
            for v,alive in ns: cs[w[v]]|=alive
            one=two=three=0
            for x in cs: three|=two&x; two|=one&x; one|=x
            B.append((d2&~two)|(d3&~three))
        T={j:self.L[j] for j,f in enumerate(self.F) if len({w[v] for v in f})<3 and self.L[j]}
        return B,T
    def pairs(self):
        h=[Counter(len(es) for es,_,_ in p) for p in self.P]
        return sum(prod(h[i][k[i]] for i in range(3))*(1<<(len(self.F)-1-sum(k))) for k in product(*h))

class Oracle:
    def __init__(self,ns,fs):
        self.ns=ns; self.fs=fs; n=len(ns)
        self.s=Solver(name="g4"); add=self.s.add_clause
        x=lambda v,c: 1+4*v+c
        self.q=[1+4*n+v for v in range(n)]
        self.r=[1+5*n+j for j in range(len(fs))]
        for v,N in enumerate(ns):
            add([x(v,c) for c in range(4)])
            for a,b in combinations(range(4),2): add([-x(v,a),-x(v,b)])
            if N:
                for P in combinations(range(4),min(3,len(N))-1):
                    add([-self.q[v]]+[x(u,c) for u in N for c in range(4) if c not in P])
        for r,f in zip(self.r,fs):
            for u,v in combinations(f,2):
                for c in range(4): add([-r,-x(u,c),-x(v,c)])
        for v in range(min(n,3)):
            for c in range(1,4): add([-x(v,c)]+[x(u,c-1) for u in range(v)])
    def get(self,ass):
        if not self.s.solve(assumptions=ass): return None
        m=set(self.s.get_model())
        return tuple(next(c for c in range(4) if 1+4*v+c in m) for v in range(len(self.ns)))
    def eval(self,w):
        B={i for i,N in enumerate(self.ns) if len({w[v] for v in N})<min(3,len(N))}
        T={j for j,f in enumerate(self.fs) if len({w[v] for v in f})<3}
        return B,T

def test(H,limit=235):
    start=monotonic(); left=H.full; uni=0; picks=Counter(); last=start; largest=None
    while left and monotonic()-start<limit:
        bit=left&-left; z=bit.bit_length()-1
        ns,ids,outer,D=H.at(z); fs=[H.F[j] for j in ids]; C=Oracle(ns,fs)
        common=H.full; k=0
        def use(w):
            nonlocal k,common,uni
            B,T=H.defects(w); b,t=C.eval(w)
            assert {i for i,y in enumerate(B) if y&bit}==b
            assert {j for j,y in T.items() if y&bit}=={ids[j] for j in t}
            # For these other cuts no new deficiency and no new surviving
            # nonrainbow face appear, so the very same untouched sets still pass.
            bad=0; allbad=0
            for y in (*B,*T.values()):
                allbad|=y
                if not y&bit: bad|=y
            common&=~bad; k+=1
            if (H.full^allbad)&~uni: uni|=H.orbit(H.full^allbad)
            return b,t
        try:
            w=C.get(C.q+C.r)
            if w is not None: assert use(w)==(set(),set())
            else:
                n=H.n; u=list(range(1,n+1)); h=list(range(n+1,n+1+len(fs)))
                with Solver(name='g4') as A:
                    for f,t in zip(fs,h):
                        for v in f: A.add_clause([-t,-u[v]])
                        A.add_clause([t]+[u[v] for v in f])
                    while A.solve():
                        m=set(A.get_model())
                        q=[x for x,v in zip(C.q,u) if v in m]
                        r=[x for x,t in zip(C.r,h) if t in m]
                        w=C.get(C.q+r)
                        if w is None: w=C.get(q+C.r)
                        if w is None: w=C.get(q+r)
                        if w is None:
                            marks=[f for t,f in zip(h,fs) if t in m]
                            final=[list(vs) for vs in ns]
                            for f in marks:
                                g=len(final); final.append(list(f))
                                for v in f: final[v].append(g)
                            direct=Oracle(final,[])
                            try: assert direct.get(direct.q) is None
                            finally: direct.s.delete()
                            print("CANDIDATE",H.K,D,outer,fs,marks,flush=True)
                            return
                        B,T=use(w); clause=[u[v] for v in B]+[h[j] for j in T]
                        assert not any(t in m for t in clause)
                        A.add_clause(clause)
        finally: C.s.delete()
        assert bit&common
        left&=~(uni|H.orbit(common))
        picks[k]+=1
        if largest is None or k>largest[0]: largest=(k,z,D)
        if monotonic()-last>55:
            print("progress",H.N-left.bit_count(),"of",H.N,"seed cuts",sum(picks.values()),flush=True)
            last=monotonic()
    print("cuts",H.N,"cut-markings",H.pairs(),"certified cuts",H.N-left.bit_count(),
          "certified by a universal witness",uni.bit_count(),
          "seed cuts by cover size",sorted(picks.items()),"largest",largest,
          "seconds",round(monotonic()-start,1),flush=True)
'''
Path("coord_batch4.py").write_text(src)
exec(src)
K=(1,)*5
H=Family((K,K,K),6)
print("Three spherical sleeves and caps:",H.n,"vertices; paths per arm",H.dims,
      "by length",sorted(Counter(len(es) for es,_,_ in H.P[0]).items()),flush=True)
test(H)
```
