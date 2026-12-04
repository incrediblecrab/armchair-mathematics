```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from random import Random
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose3

class Gates:
    def __init__(self):
        self.n=1; self.cs=[[1]]; self.g={}
    def new(self):
        self.n+=1; return self.n
    def A(self,*xs):
        k=frozenset(xs)
        if -1 in k or any(-i in k for i in k): return -1
        k=k-{1}
        if not k: return 1
        if len(k)==1: return next(iter(k))
        if k not in self.g:
            z=self.new(); self.g[k]=z
            self.cs.extend([[-z,i] for i in sorted(k)])
            self.cs.append([z]+sorted(-i for i in k))
        return self.g[k]
    def O(self,*xs): return -self.A(*(-x for x in xs))

@lru_cache(maxsize=2048)
def layout(word):
    c=(0,)+tuple(1<<(x-1) if x else 0 for x in word)+(0,)
    F=(1<<max(word))-1
    spans=[(b,c.index(b),len(c)-1-c[::-1].index(b)) for b in sorted(set(c)-{0})]
    U=[]; base=[]
    for v,b in enumerate(c):
        fixed=b|sum(i for i,l,r in spans if r<=v)
        free=sum(i for i,l,r in spans if l<v<r)
        U.append(tuple(fixed|h for h in range(F+1) if not h&~free))
        base.append(fixed)
    return c,F,U,base

def induction(c,F,D,own):
    W={}; pol={}
    for v in reversed(range(len(c))):
        for h in range(F+1):
            gs=[w for w in D[v] if W[w,h|c[w]]]
            W[v,h]=h!=F and (not D[v] or (bool(gs) if own[v] else len(gs)==len(D[v])))
            if own[v] and W[v,h]: pol[v,h]=gs[0]
    return W[0,0],pol

def inner(c,F,D,own):
    f=Gates(); H=[set() for _ in c]; H[0].add(0)
    for v in range(len(c)):
        for w in D[v]: H[w].update(h|c[w] for h in H[v])
    R={(v,q,h):f.new() for v in range(len(c)) for q in (0,1) for h in sorted(H[v])}
    f.cs.append([R[0,0,0]])
    for (v,q,h),x in R.items():
        if h==F: f.cs.append([-x])
    sel={}; bit={}
    for v in range(len(c)-1):
        for q in (0,1):
            if own[v]:
                xs=[f.new() for _ in D[v]]
                f.cs.append(xs); f.cs.extend([[-a,-b] for a,b in combinations(xs,2)])
                sel.update({(v,q,w):x for w,x in zip(D[v],xs)})
            for w in D[v]:
                b=bit[v,w,q]=f.new(); e=sel.get((v,q,w),1)
                for h in H[v]:
                    g=h|c[w]; p=[-R[v,q,h],-e]
                    f.cs.extend([p+[b,R[w,0,g]],p+[-b,R[w,1,g]]])
    with Glucose3(bootstrap_with=f.cs) as s:
        if not s.solve(): return None,f.cs
        m=set(s.get_model())
    pick={(v,q):next(w for w in D[v] if sel.get((v,q,w),1) in m)
          for v in range(len(c)-1) for q in (0,1)}
    bit={key:int(x in m) for key,x in bit.items()}
    T={}
    for v in reversed(range(len(c))):
        for q in (0,1):
            ws=[pick[v,q]] if own[v] and D[v] else D[v]
            T[v,q]={h for h in range(F) if all((h|c[w]) in T[w,bit[v,w,q]] for w in ws)}
    assert 0 in T[0,0]
    return (pick,bit,T),None

def proof(cnf):
    with Glucose3(bootstrap_with=cnf,with_proof=True) as s:
        assert not s.solve()
        lines=s.get_proof() or []
    db=[set(c) for c in cnf]; count=0
    for line in lines+['0']:
        if line.startswith('d'): continue
        C=set(map(int,line.split()[:-1])); vals={-x for x in C}
        conflict=any(-x in vals for x in vals)
        while not conflict:
            change=False
            for d in db:
                if d&vals: continue
                rest=[x for x in d if -x not in vals]
                if not rest: conflict=True; break
                if len(rest)==1: vals.add(rest[0]); change=True
            if not change: break
        assert conflict
        db.append(C); count+=1
    return count,sha256('\n'.join(lines).encode()).hexdigest()

class Search:
    def __init__(self,word):
        self.c,self.F,self.U,base=c,F,U,base=layout(word)
        self.n=n=len(c); self.f=f=Gates(); A,O=f.A,f.O
        self.e=e={(v,w):f.new() for v in range(n) for w in range(v+1,n)}
        self.ad=d=[f.new() for _ in range(n-1)]+[-1]
        self.im=im={(v,w,h):(-1 if base[w]&~(h|c[w]) else h|c[w])
                    for v,w in e for h in U[v]}
        W={}; good={}; goodedge={}; move={}
        for v in reversed(range(n)):
            ws=list(range(n-1,v,-1))
            if ws: f.cs.append([e[v,w] for w in ws])
            for h in U[v]:
                if h==F: W[v,h]=-1; continue
                prev=-1; ea=[]
                for w in ws:
                    g=good[v,w,h]=W.get((w,im[v,w,h]),1)
                    x=goodedge[v,w,h]=A(e[v,w],g)
                    move[v,w,h]=A(e[v,w],O(-d[v],A(g,-prev)))
                    prev=O(prev,x); ea.append(O(-e[v,w],g))
                W[v,h]=A(O(-d[v],prev),O(d[v],A(*ea)))
        f.cs.append([W[0,0]])
        inc={(v,h):[] for v in range(n) for h in U[v]}
        allinc={key:[] for key in inc}
        inc[0,0]=[1]; allinc[0,0]=[1]; P={}; R={}
        for v in range(n):
            for h in U[v]:
                P[v,h]=O(*inc[v,h]); R[v,h]=O(*allinc[v,h])
                for w in range(v+1,n):
                    g=im[v,w,h]
                    if g!=-1:
                        if h!=F: inc[w,g].append(A(P[v,h],move[v,w,h]))
                        allinc[w,g].append(A(R[v,h],e[v,w]))
        for v in range(n-1):
            ws=range(v+1,n); hs=[h for h in U[v] if h!=F]
            for w in ws:
                f.cs.append([-d[v],-e[v,w]]+[e[v,z] for z in ws if z!=w])
                missing=O(*(A(P[v,h],-good[v,w,h]) for h in hs))
                unique=O(*(A(P[v,h],good[v,w,h],
                             *(-goodedge[v,z,h] for z in ws if z!=w)) for h in hs))
                f.cs.extend([[d[v],e[v,w],missing],[-d[v],-e[v,w],unique]])

        S=[{} for _ in c]; S[-1]={0:1}
        for v in reversed(range(n-1)):
            terms={}
            for w in range(v+1,n):
                for t,x in S[w].items():
                    terms.setdefault(t|c[w],[]).append(A(e[v,w],x))
            S[v]={t:O(*xs) for t,xs in terms.items()}
        def wide(v,T):
            if len(U[v])<8: return -1
            L={(h,j):-O(*(x for t,x in S[v].items() if (h|t)==F and (j|t)!=F))
               for h in U[v] for j in U[v] if h!=j}
            one=two=three=-1
            for h in U[v]:
                mx=A(T[v,h],*(-A(T[v,j],L[h,j],1 if h<j else -L[j,h])
                              for j in U[v] if j!=h))
                three=O(three,A(two,mx)); two=O(two,A(one,mx)); one=O(one,mx)
            return three
        WR={key:A(x,R[key]) for key,x in W.items()}; danger={}
        for v in reversed(range(n)):
            danger[v]=O(wide(v,WR),*(A(e[v,w],danger[w]) for w in range(v+1,n)))
        f.cs.append([O(*(A(wide(v,P),danger[v]) for v in range(n)))])

        # Rules valid for a counterexample minimal in its number of uncolored
        # internal vertices. An edge on no completing path may instead end
        # at the sink. This preserves the unrestricted win and any reduced
        # winning controller lifts, since taking such an edge is harmless.
        L={}
        def live(v,w):
            if (v,w) not in L:
                L[v,w]=A(e[v,w],O(*(A(R[v,h],O(*(x for t,x in S[w].items()
                                if (h|c[w]|t)==F))) for h in U[v])))
            return L[v,w]
        # reach[v,w] requires all vertices of the positive-length path before
        # w, INCLUDING v, to belong to Eve.
        reach={}
        for v in reversed(range(n-1)):
            for w in range(v+1,n):
                reach[v,w]=A(-d[v],O(e[v,w],*(A(e[v,z],reach[z,w])
                                               for z in range(v+1,w))))
        for v in range(1,n-1):
            if c[v]: continue
            ps=list(range(v)); ws=list(range(v+1,n))
            f.cs.append([live(p,v) for p in ps])
            for p in ps:
                other=O(*(live(z,v) for z in ps if z!=p))
                # After redirecting dead incoming edges, a single predecessor
                # of the same owner permits flattening p->v->w into p->w.
                f.cs.extend([[-live(p,v),other,d[p],d[v]],
                             [-live(p,v),other,-d[p],-d[v]]])
            essential=[]
            for w in ws:
                essential.append(A(live(v,w),*(-A(live(v,z),reach[z,w])
                                                for z in ws if z<w)))
            # If Eve has only one essential exit w, contract v to w. Every
            # other live exit z is simulated by the Eve path w..z: compose
            # the controller's updates, with the simulated mask a superset.
            one=two=-1
            for x in essential:
                two=O(two,A(one,x)); one=O(one,x)
            f.cs.append([d[v],two])
        self.s=Glucose3(bootstrap_with=f.cs); self.sent=len(f.cs)

    def cut(self,pick,bit,T):
        f=self.f; A,O=f.A,f.O; bad={}; ok={}
        for v in reversed(range(self.n)):
            for q in (0,1):
                ws=sorted(range(v+1,self.n),key=lambda w:(w!=pick.get((v,q)),-w))
                prior=-1; allowed={}
                for w in ws:
                    allowed[w]=A(self.e[v,w],O(-self.ad[v],-prior))
                    prior=O(prior,self.e[v,w])
                safe=T[v,q].intersection(self.U[v])
                for h in self.U[v]:
                    bad[v,q,h]=1 if h==self.F else O(*(A(allowed[w],bad.get(
                        (w,bit.get((v,w,q),q),self.im[v,w,h]),-1)) for w in ws))
                good={}
                for w in ws:
                    image={self.im[v,w,h] for h in safe}-{-1}
                    good[w]=1 if not image else O(*(ok[w,t] for t in (0,1) if image<=T[w,t]))
                ok[v,q]=1 if not safe else A(
                    O(-self.ad[v],O(*(A(self.e[v,w],good[w]) for w in ws))),
                    O(self.ad[v],A(*(O(-self.e[v,w],good[w]) for w in ws))))
        f.cs.extend([[bad[0,0,0]],[-ok[0,0]]])
        self.s.append_formula(f.cs[self.sent:]); self.sent=len(f.cs)

def search(word,deadline):
    a=Search(word); count=0
    try:
        while monotonic()<deadline:
            a.s.conf_budget(220)
            ans=a.s.solve_limited()
            if ans is None: continue
            if not ans: return 'UNSAT',count
            m=set(a.s.get_model())
            D=[[w for w in range(v+1,a.n) if a.e[v,w] in m] for v in range(a.n)]
            own=[x in m for x in a.ad[:-1]]+[False]
            win,pol=induction(a.c,a.F,D,own); assert win
            ctl,cnf=inner(a.c,a.F,D,own); count+=1
            if ctl is None:
                print('WITNESS word, successors (add sink loop), Adam vertices, policy:',
                      word,D,[v for v,x in enumerate(own) if x],pol,flush=True)
                print('independent RUP:',proof(cnf),flush=True); return 'WITNESS',count
            a.cut(*ctl)
        return 'timeout',count
    finally: a.s.delete()

def words(k,r):
    def rec(seq,counts):
        if len(seq)==2*k: yield seq
        else:
            for x in range(min(len(counts)+1,k)):
                if x==len(counts): yield from rec(seq+(x+1,),counts+(1,))
                elif counts[x]==1: yield from rec(seq+(x+1,),counts[:x]+(2,)+counts[x+1:])
    for s in rec((),()):
        for places in combinations(range(2*k+r),r):
            it=iter(s); yield tuple(0 if i in places else next(it) for i in range(2*k+r))

def classify(w):
    c,F,U,base=layout(w)
    if max(map(len,U))<8: return 'width'
    big=[v for v in range(len(c)) if len(U[v])>=4]
    # Before first big, live masks form a chain of at most two. Fix a
    # positional Adam move winning from the largest winning live mask at each
    # vertex. Make that prefix Eve-only and shortcut its uncolored vertices.
    # Lift a reduced controller by storing the actual live mask in the
    # prefix and initializing a winning suffix bit on each exit. For each
    # exiting live mask such a bit exists: its projected prefix is legal.
    # After last big, all successor winning domains on live masks are nested.
    # At every vertex fix a representative successor attaining the union
    # (Adam) or intersection (Eve), without changing W; contract uncolored
    # vertices. When lifting, switch on entry to the original suffix's
    # uniform positional winning policy; the entry mask is known to win.
    if any(not c[v] and (v<big[0] or v>big[-1]) for v in range(1,len(c)-1)):
        return 'smaller'
    return 'SAT search'

def batch(k,r,end,limit,seed):
    bins=Counter(); hard=[]
    for w in words(k,r):
        b=classify(w); bins[b]+=1
        if b=='SAT search': hard.append(w)
    Random(seed).shuffle(hard)
    ctr=Counter(); count=0; missed=[]
    for w in hard:
        now=monotonic()
        if now>=start+end: break
        status,n=search(w,min(start+end,now+limit))
        ctr[status]+=1; count+=n
        if status=='WITNESS': raise SystemExit
        if status=='timeout': missed.append(''.join(map(str,w)))
    print('k,r',k,r,'orders',sum(bins.values()),'classification',dict(bins),
          'minimal witness search',dict(ctr),'unattempted',len(hard)-sum(ctr.values()),
          'inner tests',count,'timeouts',missed[:24],
          'elapsed',round(monotonic()-start,2),flush=True)
    return not missed and sum(ctr.values())==len(hard)

start=monotonic()
done4=batch(4,3,200,2.4,8104)
done3=batch(3,5,222,1.4,8103)
if done3: batch(3,6,240,1.2,8203)
if done4: batch(4,4,276,1.9,8204)
```
