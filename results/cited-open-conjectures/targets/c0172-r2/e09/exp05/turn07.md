```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
def edge(a,b): return tuple(sorted((a,b)))
def sides(f): return [edge(v,f[(i+1)%len(f)]) for i,v in enumerate(f)]
def split(w,e):
    i,=[i for i,x in enumerate(sides(w)) if x==e]
    return w[i+1:]+w[:i+1]
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def pred(f): return sum(1<<p for p in range(16) if f(p))
DYN=[pred(lambda p,d=d:p.bit_count()>=d) for d in range(4)]
TRUE=(1<<16)-1
def seen(w,N):
    x=0
    for v in N: x|=1<<w[v]
    return x
def var(v,c): return 1+4*v+c
@lru_cache(None)
def forbidden(rule):
    return [p for p in range(16) if not rule>>p&1 and
            all(rule>>(p|(1<<c))&1 for c in range(4) if not p>>c&1)]
def demand(S,N,rule,act):
    for p in forbidden(rule):
        S.add_clause(act+[var(v,c) for v in N for c in range(4) if not p>>c&1])
def base(S,n):
    for v in range(n):
        S.add_clause([var(v,c) for c in range(4)])
        for a,b in combinations(range(4),2): S.add_clause([-var(v,a),-var(v,b)])
def read(S,n):
    m=set(S.get_model())
    return tuple(next(c for c in range(4) if var(v,c) in m) for v in range(n))
@lru_cache(None)
def planes(m):
    full=(1<<(1<<m))-1
    return full,[(full//((1<<(1<<i))+1))<<(1<<i) for i in range(m)]

class Shore:
    def __init__(self,K,D,N,F,detour):
        self.K,self.D,self.N,self.F,self.detour=K,D,N,F,detour
        self.full,self.H=planes(len(F))
        self.U=[self.full]*11
        for f,h in zip(F,self.H):
            for v in f: self.U[v]&=~h
        self.cache={}
    def good(self,word,ports,limits=()):
        if limits and any(len(self.N[i])>d for i,d in enumerate(limits)): return 0
        key=(word,ports)
        if key in self.cache: return self.cache[key]
        full=self.full; q=list(range(45,56)); r=list(range(56,56+len(self.F)))
        act=dict(zip(q+r,self.U+self.H))
        rules=ports+tuple(DYN[min(3,len(N))] for N in self.N[5:])
        with Solver(name='g4') as S:
            base(S,11)
            for v,c in enumerate(word): S.add_clause([var(v,c)])
            for N,P,z in zip(self.N,rules,q): demand(S,N,P,[-z])
            for f,z in zip(self.F,r):
                for a,b in combinations(f,2):
                    for c in range(4): S.add_clause([-z,-var(a,c),-var(b,c)])
            def accept():
                w=read(S,11); assert w[:5]==word
                ans=full
                for N,P,h in zip(self.N,rules,self.U):
                    if not P>>seen(w,N)&1: ans&=~h
                for f,h in zip(self.F,self.H):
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
                    assert bit&covered; left&=~covered
        self.cache[key]=g
        return g

def shores(K):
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
        detour=split(w,(2,3))
        if detour[0]!=2: detour=detour[::-1]
        assert detour[0]==2 and detour[-1]==3
        outer=(0,1)+detour+(4,)
        fs=[f for k,f in enumerate(F) if k not in js]
        cnt=Counter(e for f in fs+[outer] for e in sides(f))
        assert set(cnt)==set(inc)-set(D) and set(cnt.values())=={2}
        N=[[] for _ in range(11)]
        for a,b in cnt: N[a].append(b); N[b].append(a)
        assert all(N) and 11-len(cnt)+len(fs)+1==2
        yield Shore(K,D,N,fs,detour)
        if len(D)<6:
            for e in sides(F[j]):
                for k in inc[e]:
                    if k not in js:
                        a=split(w,e); b=split(F[k],e)
                        if a[-1]!=b[0]: b=b[::-1]
                        assert (a[-1],a[0])==(b[0],b[-1])
                        yield from rec(k,D+(e,),js|{k},a+b[1:-1])
    j,=inc[2,3]
    yield from rec(j,((2,3),),{j},F[j])

# On the three seams set midpoint colors to 0,1,2 in cyclic order, hub to 3.
# A seam state specifies its endpoint color and a private-neighbor shade.
# At a degree-two endpoint the two incident shores must offer different
# private shades; at degree one the other shore alone sets the threshold.
def easy(A):
    cs={0:A.full}
    for l,r in product(range(6),repeat=2):
        word=(3,0,1+l//3,(2+r//3)%3,1)
        shades=((1,2,3)[l%3],(2,0,3)[r%3])
        rules=[DYN[min(len(N),3)] for N in A.N[:5]]; rules[0]=TRUE
        for v,c in zip((2,3),shades):
            if len(A.N[v])==2: rules[v]&=pred(lambda p:p>>c&1)
        g=A.good(word,tuple(rules)); new={}; b=1<<(6*l+r)
        for t,h in cs.items():
            if h&g: new[t|b]=h&g
            if h&~g: new[t]=h&~g
        cs=new
    assert sum(h.bit_count() for h in cs.values())==1<<len(A.F)
    return cs

I=[(0,1+2*i,2+2*i,2+2*((i+1)%3),1+2*((i+1)%3))+tuple(range(7+6*i,13+6*i))
   for i in range(3)]
def rectangle(seed):
    N=[set() for _ in range(25)]; fs=[]; marks=[]; outer=[]
    for im,(A,m) in zip(I,seed):
        for v,ns in enumerate(A.N): N[im[v]].update(im[u] for u in ns)
        ff=[tuple(im[v] for v in f) for f in A.F]
        fs+=ff; marks.extend(ff[j] for j in bits(m))
        outer.extend(im[v] for v in A.detour[:-1])
    cnt=Counter(e for f in fs+[outer] for e in sides(f))
    assert set(cnt.values())=={2} and set(cnt)=={edge(v,w) for v,ns in enumerate(N) for w in ns}
    assert 25-len(cnt)+len(fs)+1==2
    final=[s.copy() for s in N]
    for f in marks:
        g=len(final); final.append(set(f))
        for v in f: final[v].add(g)
    with Solver(name='g4') as S:
        base(S,len(final))
        for ns in final: demand(S,ns,DYN[min(3,len(ns))],[])
        if not S.solve():
            print("UNRESTRICTED UNSAT: outer",outer,"bounded core faces",fs,
                  "marks",marks,"shore parameters",[(A.K,A.D,m) for A,m in seed],flush=True)
            raise SystemExit
        w=read(S,len(final))
    assert all(seen(w,ns).bit_count()>=min(3,len(ns)) for ns in final)
    words=[tuple(w[v] for v in im[:5]) for im in I]
    rules=[[TRUE]*5 for _ in I]; limits=[[99]*5 for _ in I]
    for v in range(7):
        occ=[(i,im.index(v)) for i,im in enumerate(I) if v in im[:5]]
        t=min(3,len(N[v])); dom=[]; observed=[]
        for i,k in occ:
            A,m=seed[i]
            common=((1,4),(0,2),(1,),(4,),(0,3))[k]
            s=seen(words[i],common)
            dom.append([p for p in range(16) if p&s==s])
            observed.append(seen([w[a] for a in I[i]],A.N[k]) if A.U[k]>>m&1 else 15)
            if t<3: limits[i][k]=len(A.N[k])
        def ok(sets):
            for masks in product(*sets):
                u=0
                for p in masks: u|=p
                if u.bit_count()<t: return False
            return True
        sets=[{p for p in d if p&o==o} for d,o in zip(dom,observed)]
        assert ok(sets)
        for a in range(len(occ)):
            for p in sorted(dom[a],key=lambda p:(p.bit_count(),p)):
                if p in sets[a]: continue
                new=sets.copy(); new[a]=sets[a]|{q for q in dom[a] if q&p==p}
                if ok(new): sets=new
        for a,(i,k) in enumerate(occ): rules[i][k]=pred(lambda p:any(p&q==q for q in sets[a]))
    return [(word,tuple(rule),tuple(lim)) for word,rule,lim in zip(words,rules,limits)]

def count(g): return sum(h.bit_count() for _,h in g)
def divide(g,contract):
    yes=[]; no=[]
    for A,h in g:
        b=A.good(*contract)
        if h&b: yes.append((A,h&b))
        if h&~b: no.append((A,h&~b))
    return yes,no

def run():
    gs=defaultdict(list); lengths=Counter()
    for K in product(range(5),repeat=5):
        if sum(K)!=5: continue
        for A in shores(K):
            lengths[len(A.D)]+=1
            for lang,h in easy(A).items(): gs[lang].append((A,h))
    L=sorted(gs); G=[gs[a] for a in L]; weights=list(map(count,G)); N=sum(weights)
    print("Spherical independent sleeves; 121 shapes; local cuts",sorted(lengths.items()),
          "marked shores",N,"types",len(L),"empty-language marked shores",sum(weights[i] for i,a in enumerate(L) if not a),
          "ordered triple cuts",sum(lengths.values())**3,"cut-markings",N**3,
          "setup seconds",round(monotonic()-start,1),flush=True)
    W=[sum(1<<b for b in range(6) if b//3==a//3 and b!=a) for a in range(6)]
    def join(rows,s):
        u=0
        for i in bits(s): u|=rows[i]
        return u
    tables=[]; initial=[]
    for a in L:
        rows=[(a>>(6*i))&63 for i in range(6)]
        table=[join(W,join(rows,s)) for s in range(64)]
        tables.append(table); initial.append([table[s] for s in W])
    cols=[[sum(1<<(6*i+j) for i in bits(s)) for s in range(64)] for j in range(6)]
    alltypes=(1<<len(L))-1
    avoid=[sum(1<<i for i,a in enumerate(L) if not(a>>j&1)) for j in range(36)]
    @lru_cache(maxsize=60000)
    def missed(rel):
        b=alltypes
        for j in bits(rel):
            b&=avoid[j]
            if not b: break
        return b
    @lru_cache(None)
    def weight(Q): return sum(weights[i] for i in bits(Q))
    boxes=[]; initialleft=0
    for i,rows in enumerate(initial):
        bins=defaultdict(int)
        for j,T in enumerate(tables):
            rel=sum(cols[k][T[r]] for k,r in enumerate(rows))
            miss=missed(rel)
            if miss: bins[miss]|=1<<j
        for Q,P in bins.items():
            size=weights[i]*weight(P)*weight(Q)
            boxes.append((size,i,P,Q)); initialleft+=size
    print("Cyclic contracts certified",N**3-initialleft,"unresolved",initialleft,
          "disjoint remaining boxes",len(boxes),"seconds",round(monotonic()-start,1),flush=True)
    @lru_cache(maxsize=100)
    def pack(Q): return [entry for i in bits(Q) for entry in G[i]]
    left=initialleft; models=0; peak=0; last=monotonic()
    for _,i,P,Q in sorted(boxes,reverse=True):
        todo=[(G[i],pack(P),pack(Q))]
        while todo and monotonic()-start<225:
            g,h,k=todo.pop()
            seed=[(A,(m&-m).bit_length()-1) for A,m in (g[0],h[0],k[0])]
            con=rectangle(seed)
            parts=[divide(b,c) for b,c in zip((g,h,k),con)]
            for (A,m),c in zip(seed,con): assert A.good(*c)>>m&1
            (g1,g0),(h1,h0),(k1,k0)=parts
            gain=count(g1)*count(h1)*count(k1)
            assert gain>0
            left-=gain; peak=max(peak,gain); models+=1
            if g0: todo.append((g0,h,k))
            if h0: todo.append((g1,h0,k))
            if k0: todo.append((g1,h1,k0))
            if monotonic()-last>50:
                print("adaptive models",models,"still unresolved",left,flush=True)
                last=monotonic()
        if monotonic()-start>=225: break
    assert 0<=left<=initialleft
    print("RESULT: ordered simultaneous spherical cut-markings certified",N**3-left,
          "of",N**3,"unresolved",left,"unrestricted joint witnesses",models,
          "largest adaptive rectangle",peak,"seconds",round(monotonic()-start,1),flush=True)
run()
```
