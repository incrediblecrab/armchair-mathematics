```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
from time import monotonic
import numpy as np

def I(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def M(z): return sum(1<<j for j in z)
def U(z): return reduce(or_,z,0)

def petersens():
    E=list(cb(range(5),2))
    D=[(i,j) for i,j in cb(range(10),2) if set(E[i])&set(E[j])]
    inc=[M(j for j,e in enumerate(D) if i in e) for i in range(10)]
    col=[M(c) for k in (4,3,2) for c in cb(range(10),k) if all(e in D for e in cb(c,2))]
    sup=[tuple(I(c)) for c in col]
    cv=[M(j for j,(a,b) in enumerate(D) if v>>a&1 and v>>b&1) for v in col]
    opts=[[i for i,v in enumerate(cv) if v>>j&1] for j in range(len(D))]
    perms=[]
    for p in permutations(range(5)):
        row=[E.index(tuple(sorted((p[i],p[j])))) for i,j in E]
        perms.append([1<<(2*col.index(M(row[i] for i in c))) for c in sup])
    seen=set(); result=[]
    def extras(lo,r,ok,z,code):
        if code not in seen:
            cnt=Counter(z); seen.update(sum(q[i]*v for i,v in cnt.items()) for q in perms)
            K=[col[i] for i in z]+[1<<i for i,a in enumerate(r) for _ in range(a)]
            result.append(tuple(M(a for a,c in enumerate(K) if c>>i&1) for i in range(10)))
        for i in range(lo,len(col)):
            if ok>>i&1 and all(r[a] for a in sup[i]):
                R=r.copy()
                for a in sup[i]:R[a]-=1
                extras(i,R,ok,z+[i],code+(1<<(2*i)))
    def cover(m,r,ok,z,code):
        if not m: extras(0,r,ok,z,code); return
        if any(not t and h&m for t,h in zip(r,inc)): return
        poss={i for i in I(ok) if cv[i]&m and all(r[a] and (r[a]>1 or not inc[a]&m&~cv[i]) for a in sup[i])}
        for i in min(([i for i in opts[j] if i in poss] for j in I(m)),key=len):
            R=r.copy()
            for a in sup[i]:R[a]-=1
            cover(m&~cv[i],R,ok,z+[i],code+(1<<(2*i))); ok^=1<<i
    cover((1<<len(D))-1,[3]*10,(1<<len(col))-1,[],0)
    return sorted(result,key=lambda s:(U(s).bit_count(),s))

@lru_cache(None)
def copdata(n):
    C=list(cr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    cube=np.array([idx[tuple(sorted(c))] for c in product(range(n),repeat=3)]).reshape(n,n,n)
    return C,cube,tuple(np.array(z) for z in zip(*C))

@lru_cache(1024)
def patterns(N):
    H=[set() for _ in range(6)]; H[0].add((0,0,0))
    def walk(i,v,p,h,d):
        assert d<6
        H[d].add((v,h,v|p|N[i]))
        for j in I(N[i]&~(v|p)): walk(j,v|1<<j,p|N[i],h,d+1)
    for i in range(len(N)):walk(i,1<<i,0,1<<i,1)
    single={(A|B,x|y) for a in range(3) for A,x,h in H[a] for B,y,_ in H[5-a] if not h&B}
    pair={(A|B,x,y) for a in range(3) for A,x,h in H[a] for B,y,_ in H[4-a] if not h&B}
    # K4-free case; completions with a K4 were already excluded in turn 5.
    for i in range(len(N)):
        for j in I(N[i]):
            if j<=i:continue
            v=1<<i|1<<j
            pair.add((v,v,v))
            for k in I(N[i]&N[j]):
                if k>j: single.add((v|1<<k,v|1<<k))
    return single,pair

class Game:
    def __init__(self,S):
        n=len(S); self.S=S; L=list(I(U(S)))
        N=tuple(M(j for j,t in enumerate(S) if not t&s) for s in S)
        one,two=patterns(N)
        def pat(T):
            near=[M(j for j,t in enumerate(T) if not t&s) for s in S]
            full=(1<<len(T))-1; cache={}
            def f(A,x):
                if (A,x) not in cache:
                    w=full
                    for i in I(A): w&=near[i] if x>>i&1 else ~near[i]
                    cache[A,x]=w
                return cache[A,x]
            return f
        raw=[M(c) for k in range(4) for c in cb(L,k)]
        f=pat(raw); bad=U(f(A,x) for A,x in one)
        T=self.T=[t for j,t in enumerate(raw) if not bad>>j&1]
        allT=(1<<len(T))-1; self.seed=M(T.index(s) for s in S)
        contain={i:M(j for j,t in enumerate(T) if t>>i&1) for i in L}
        move=[allT&~U(contain[i] for i in I(t)) for t in T]
        f=pat(T); forbid={}
        for A,x,y in two:
            p,q=f(A,x),f(A,y)
            if p and q: forbid[p]=forbid.get(p,0)|q; forbid[q]=forbid.get(q,0)|p
        for p,q in forbid.items():
            for j in I(p):move[j]&=~q
        self.move=[v|1<<j for j,v in enumerate(move)]
        C,self.cube,self.tri=copdata(n)
        safe=[M(j for j,t in enumerate(T) if t!=s and t&s) for s in S]
        self.base=[safe[i]&safe[j]&safe[k] for i,j,k in C]
        nb=[list(I(v|1<<i)) for i,v in enumerate(N)]
        self.order=np.array(sum(nb,[])); self.offset=np.cumsum([0]+[len(q) for q in nb[:-1]])
    def solve(self,F):
        while all(F):
            ex={v:U(self.move[j] for j in I(v)) for v in set(F)}
            X=np.array([ex[v] for v in F],dtype=object)[self.cube]
            for a in range(3): X=np.bitwise_and.reduceat(X.take(self.order,axis=a),self.offset,axis=a)
            G=[v&w for v,w in zip(F,X[self.tri].tolist())]
            if G==F:return F
            F=G
        return None

def probe(S,g,F,deadline):
    # For each possible robber trace j, anchor its representative as one
    # more seed cop vertex. An unrestricted winning robber state (C,j) must
    # still survive with that extra cop destination available. This gives
    # state-specific exclusions, even if no entire initial fiber dies there.
    n=len(S); u=U(S); ix={t:j for j,t in enumerate(g.T)}
    smallC=copdata(n)[0]; slots=[k for k,c in enumerate(copdata(n+1)[0]) if c[-1]<n]
    assert [copdata(n+1)[0][k] for k in slots]==smallC
    children={}; rejected=0; cnt=Counter(); rnd=0
    while True:
        rnd+=1; old=F.copy(); oldr=rejected
        # Scarce fibers with only nonseed answers go first.
        active=U(F)&~g.seed&~rejected
        order=[]; unseen=active
        for v in sorted(set(F),key=lambda x:((x&g.seed).bit_count(),x.bit_count())):
            order.extend(I(v&unseen)); unseen&=~v
        for j in order:
            if monotonic()>deadline:return "timed",rnd,dict(cnt)
            if not any(v>>j&1 for v in F):continue
            if j not in children:
                t=g.T[j]; z=u.bit_length(); r=t|M(range(z,z+3-t.bit_count()))
                h=Game(S+(r,)); cls=[0]*len(ix)
                for k,s in enumerate(h.T): cls[ix[s&u]]|=1<<k
                children[j]=h,cls,h.T.index(r)
            h,cls,k=children[j]
            aset=((1<<len(h.T))-1)&~U(cls[l] for l in I(rejected))
            lift={v:U(cls[l] for l in I(v)) for v in set(F)}
            H=[a&aset for a in h.base]
            for s,v in zip(slots,F):H[s]&=lift[v]
            R=h.solve(H); cnt['child games']+=1
            if R is None:
                rejected|=1<<j; cnt['impossible traces']+=1
                F=[v&~(1<<j) for v in F]
            else:
                F=[v if R[s]>>k&1 else v&~(1<<j) for v,s in zip(F,slots)]
            if not all(F):return "excluded",rnd,dict(cnt)
        F=g.solve(F)
        if F is None:return "excluded",rnd,dict(cnt)
        if F==old and oldr==rejected:return "survives",rnd,dict(cnt)

rr=petersens(); assert len(rr)==159
start=monotonic(); direct=Counter(); todo=[]
for i,S in enumerate(rr):
    g=Game(S); F=g.solve(g.base)
    if F is None:direct[U(S).bit_count()]+=1
    else:todo.append((i,S,g,F))
print("K4-free Petersen seeds: direct exclusions",sorted(direct.items()),"probe needed",len(todo),flush=True)
stats=Counter(); extra=Counter(); survivors=[]; rounds=Counter()
for i,S,g,F in sorted(todo,key=lambda e:(U(e[3]).bit_count(),e[0])):
    if monotonic()-start>248:break
    res,r,c=probe(S,g,F,min(start+250,monotonic()+14))
    stats[U(S).bit_count(),res]+=1; extra.update(c); rounds[res,r]+=1
    if res!="excluded":survivors.append((i,S,res))
print("probe outcomes by label count",sorted(stats.items()),"rounds",sorted(rounds.items()),
      "work",dict(extra),"unprocessed",len(todo)-sum(stats.values()),"survivors first 8",survivors[:8],
      "seconds",round(monotonic()-start,2),flush=True)
```
