```python
from itertools import product, combinations
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
from pathlib import Path
src = r'''
from itertools import product, combinations
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def ed(u,v): return tuple(sorted((u,v)))
def sides(f): return [ed(v,f[(i+1)%len(f)]) for i,v in enumerate(f)]
def split(w,e):
    i,=[i for i,x in enumerate(sides(w)) if x==e]
    return w[i+1:]+w[:i+1]

def shores(K,depth):
    F=[]; t=0
    for z,k in enumerate(K):
        for l in range(k): F.append((z,5+(t+l)%5,5+(t+l+1)%5))
        t+=k; F.append((z,(z+1)%5,5+t%5))
    F.extend((10,5+i,5+(i+1)%5) for i in range(5))
    inc=defaultdict(list)
    for j,f in enumerate(F):
        for e in sides(f): inc[e].append(j)
    assert {e for e,l in inc.items() if len(l)==1}==set(sides(tuple(range(5))))
    def rec(j,D,js,w):
        faces=[f for i,f in enumerate(F) if i not in js]
        cnt=Counter(e for f in faces+[w] for e in sides(f))
        assert set(cnt)==set(inc)-set(D) and set(cnt.values())=={2}
        ns=[[] for _ in range(11)]
        for a,b in cnt: ns[a].append(b); ns[b].append(a)
        assert 11-len(cnt)+len(faces)+1==2 and all(ns)
        assert (0,2) not in cnt and (0,1) in cnt and (1,2) in cnt
        yield D,ns,faces
        if len(D)<depth:
            for e in sides(F[j]):
                for k in inc[e]:
                    if k not in js:
                        a=split(w,e); b=split(F[k],e)
                        if b[0]!=a[-1]: b=b[::-1]
                        assert (a[-1],a[0])==(b[0],b[-1])
                        yield from rec(k,D+(e,),js|{k},a+b[1:-1])
    e=(2,3); j,=inc[e]
    a=split(tuple(range(5)),e); b=split(F[j],e)
    if a[-1]!=b[0]: b=b[::-1]
    yield from rec(j,(e,),{j},a+b[1:-1])

@lru_cache(None)
def variables(m):
    full=(1<<(1<<m))-1
    return full,[(full//((1<<(1<<i))+1))<<(1<<i) for i in range(m)]

def pred(test): return sum(1<<p for p in range(16) if test(p))
dyn=[pred(lambda p,d=d:p.bit_count()>=min(3,d)) for d in range(4)]
def x(v,c): return 1+4*v+c
def base(S,n):
    for v in range(n):
        S.add_clause([x(v,c) for c in range(4)])
        for a,b in combinations(range(4),2): S.add_clause([-x(v,a),-x(v,b)])
def rainbow(S,f,act):
    for u,v in combinations(f,2):
        for c in range(4): S.add_clause(act+[-x(u,c),-x(v,c)])
@lru_cache(None)
def forbidden(rule):
    return [p for p in range(16) if not(rule>>p&1)
            and all(rule>>(p|(1<<c))&1 for c in range(4) if not p>>c&1)]
def demand(S,N,rule,act):
    for p in forbidden(rule):
        S.add_clause(act+[x(w,c) for w in N for c in range(4) if not p>>c&1])
def read(S,n):
    m=set(S.get_model())
    return tuple(next(c for c in range(4) if x(v,c) in m) for v in range(n))
def seen(w,N):
    p=0
    for v in N: p|=1<<w[v]
    return p

class Shore:
    def __init__(self,K,D,ns,F):
        self.K=K; self.D=D; self.ns=ns; self.F=F; self.cache={}
        self.full,self.H=variables(len(F))
        self.U=[self.full]*11
        for t,f in zip(self.H,F):
            for v in f: self.U[v]&=~t
        self.dg=tuple(min(3,len(N)) for N in ns[:3])
    def good(self,word,ports):
        ck=(word,ports)
        if ck in self.cache: return self.cache[ck]
        F=self.F; H=self.H; U=self.U; full=self.full
        rules=ports+tuple(dyn[min(3,len(N))] for N in self.ns[3:])
        q=list(range(45,56)); r=list(range(56,56+len(F)))
        act=dict(zip(q+r,U+H))
        with Solver(name='g4') as S:
            base(S,11)
            for v,c in enumerate(word): S.add_clause([x(v,c)])
            for N,rule,a in zip(self.ns,rules,q): demand(S,N,rule,[-a])
            for f,a in zip(F,r): rainbow(S,f,[-a])
            def accept():
                w=read(S,11); assert w[:3]==word
                ans=full
                for N,rule,h in zip(self.ns,rules,U):
                    if not rule>>seen(w,N)&1: ans&=~h
                for f,h in zip(F,H):
                    if seen(w,f).bit_count()!=3: ans&=~h
                return ans
            if S.solve(assumptions=q+r):
                g=accept(); assert g==full
            else:
                g=0; left=full
                while left:
                    bit=left&-left
                    ass=[z for z,h in act.items() if h&bit]
                    if S.solve(assumptions=ass):
                        covered=accept(); g|=covered
                    else:
                        covered=full
                        for z in S.get_core() or (): covered&=act[z]
                        assert not g&covered
                    assert covered&bit; left&=~covered
        self.cache[ck]=g
        return g

old=[((0,0,1),2),((0,1,1),2),((0,1,0),2),((0,0,0),2),
     ((0,1,2),0),((0,1,2),2),((0,1,2),3)]
def classes(A):
    cs={0:A.full}
    for i,(word,c) in enumerate(old):
        ports=tuple((dyn[d]&pred(lambda p:p>>c&1)) if v!=1 and d==2 else dyn[d]
                    for v,d in enumerate(A.dg))
        g=A.good(word,ports); new={}
        for t,h in cs.items():
            if h&g: new[t|(1<<i)]=h&g
            if h&~g: new[t]=h&~g
        cs=new
    return cs
def fits(a,b):
    if a&b&15: return True
    x=a>>4; y=b>>4
    return bool(x and y and (x|y).bit_count()>=2)

def model(A,am,B,bm):
    def im(v): return v if v<3 else v+8
    ns=[set() for _ in range(19)]
    for v,N in enumerate(A.ns): ns[v].update(N)
    for v,N in enumerate(B.ns): ns[im(v)].update(map(im,N))
    marks=[f for j,f in enumerate(A.F) if am>>j&1]
    marks += [tuple(map(im,f)) for j,f in enumerate(B.F) if bm>>j&1]
    final=[set(N) for N in ns]
    for f in marks:
        g=len(final); final.append(set(f))
        for v in f: final[v].add(g)
    with Solver(name='g4') as S:
        base(S,len(final))
        for N in final: demand(S,N,dyn[min(3,len(N))],[])
        if not S.solve(): return None
        w=read(S,len(final))
        assert all(seen(w,N).bit_count()>=min(3,len(N)) for N in final)
    cm={}; w=[cm.setdefault(c,len(cm)) for c in w]
    assert all(seen(w,f).bit_count()==3 for f in marks)
    return w[:11],w[:3]+w[11:19]

def rect(A,am,B,bm):
    W=model(A,am,B,bm)
    if W is None:
        print("DIRECT UNSAT",[(C.K,C.D,[f for i,f in enumerate(C.F) if m>>i&1])
                              for C,m in [(A,am),(B,bm)]],flush=True)
        raise RuntimeError("candidate")
    w,z=W; word=tuple(w[:3]); ra=[]; rb=[]
    for v,N0 in enumerate(((1,),(0,2),(1,))):
        s=seen(w,N0); t=min(3,A.dg[v]+B.dg[v]-len(N0))
        opts=[]
        def poss(C,h):
            return [p for p in range(16) if p&s==s and
                    (p==15 or C.dg[v]==3 or (p&~s).bit_count()<=C.dg[v]-len(N0))]
        aa=poss(A,am); bb=poss(B,bm)
        a=seen(w,A.ns[v]) if A.U[v]>>am&1 else 15
        b=seen(z,B.ns[v]) if B.U[v]>>bm&1 else 15
        assert (a|b).bit_count()>=t and a in aa and b in bb
        # A maximal rectangle of locally admissible neighbor masks. Mask 15
        # also represents a port rescued by an incident marked triangle.
        for rev in (0,1):
            X,Y,ax,by=(aa,bb,a,b) if not rev else (bb,aa,b,a)
            for p in X:
                if p&ax!=p: continue
                V=[y for y in Y if (p|y).bit_count()>=t]
                if by not in V: continue
                U=[x for x in X if all((x|y).bit_count()>=t for y in V)]
                assert ax in U
                P=pred(lambda v:any(v&x==x for x in U))
                Q=pred(lambda v:any(v&y==y for y in V))
                opts.append((len(U)*len(V),len(U)+len(V),P if not rev else Q,Q if not rev else P))
        _,_,P,Q=max(opts)
        assert all((p|q).bit_count()>=t for p in aa if P>>p&1 for q in bb if Q>>q&1)
        ra.append(P); rb.append(Q)
    return word,tuple(ra),tuple(rb)

def number(A): return sum(h.bit_count() for _,h in A)
def partition(A,word,r):
    yes=[]; no=[]
    for C,h in A:
        g=C.good(word,r)
        if h&g: yes.append((C,h&g))
        if h&~g: no.append((C,h&~g))
    return yes,no

def run(depth=6,limit=245):
    start=monotonic(); groups=defaultdict(list); lengths=Counter(); peak=0
    for K in product(range(5),repeat=5):
        if sum(K)!=5: continue
        for D,ns,F in shores(K,depth):
            A=Shore(K,D,ns,F); lengths[len(D)]+=1
            cs=classes(A)
            assert sum(h.bit_count() for h in cs.values())==1<<len(F)
            for c,h in cs.items(): groups[c,A.dg].append((A,h))
    N=sum(number(g) for g in groups.values()); todo=[]; init=0
    for i,((a,da),g) in enumerate(groups.items()):
        for j,((b,db),h) in enumerate(groups.items()):
            if i>j or fits(a,b): continue
            weight=1+(i!=j); todo.append((g,h,weight))
            init+=weight*number(g)*number(h)
    print("depth",depth,"shore cuts",sorted(lengths.items()),"marked shores",N,"bins",len(groups),
          "initial unresolved",init,"of",N*N,"rectangles",len(todo),
          "setup seconds",round(monotonic()-start,1),flush=True)
    left=init; models=0; last=start; wordhist=Counter()
    while todo and monotonic()-start<limit:
        g,h,m=todo.pop()
        A,x=g[0]; B,y=h[0]
        am=(x&-x).bit_length()-1; bm=(y&-y).bit_length()-1
        word,pa,pb=rect(A,am,B,bm)
        g1,g0=partition(g,word,pa); h1,h0=partition(h,word,pb)
        assert A.good(word,pa)>>am&1 and B.good(word,pb)>>bm&1
        gain=m*number(g1)*number(h1); left-=gain
        if gain>peak: peak=gain
        if g0: todo.append((g0,h,m))
        if h0: todo.append((g1,h0,m))
        models+=1; wordhist[word]+=1
        if monotonic()-last>50:
            print("remaining",left,"models",models,"pending rectangles",len(todo),flush=True)
            last=monotonic()
    assert left==sum(m*number(g)*number(h) for g,h,m in todo)
    print("unresolved",left,"ordered cut-markings certified",N*N-left,
          "joint cuts",sum(lengths.values())**2,"adaptive joint witnesses",models,
          "largest gain",peak,"seam words used",sorted(wordhist.items()),
          "seconds",round(monotonic()-start,1),flush=True)
'''
Path("coordinated_exact6.py").write_text(src)
exec(src)
run()
```
