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
        self.n=1; self.cs=[[1]]; self.cache={}
    def var(self):
        self.n+=1; return self.n
    def A(self,*xs):
        k=frozenset(xs)
        if -1 in k or any(-i in k for i in k): return -1
        k=k-{1}
        if not k: return 1
        if len(k)==1: return next(iter(k))
        if k not in self.cache:
            z=self.var(); self.cache[k]=z
            self.cs.extend([[-z,i] for i in sorted(k)])
            self.cs.append([z]+sorted(-i for i in k))
        return self.cache[k]
    def O(self,*xs): return -self.A(*(-x for x in xs))

def layout(word):
    c=(0,)+tuple(1<<(x-1) if x else 0 for x in word)+(0,)
    F=(1<<max(word))-1
    bits=sorted(set(c)-{0})
    spans=[(b,c.index(b),len(c)-1-c[::-1].index(b)) for b in bits]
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
    R={(v,q,h):f.var() for v in range(len(c)) for q in (0,1) for h in sorted(H[v])}
    f.cs.append([R[0,0,0]])
    for (v,q,h),x in R.items():
        if h==F: f.cs.append([-x])
    sel={}; bit={}
    for v in range(len(c)-1):
        for q in (0,1):
            if own[v]:
                xs=[f.var() for _ in D[v]]
                f.cs.append(xs); f.cs.extend([[-a,-b] for a,b in combinations(xs,2)])
                sel.update({(v,q,w):x for w,x in zip(D[v],xs)})
            for w in D[v]:
                b=bit[v,w,q]=f.var(); e=sel.get((v,q,w),1)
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
        self.e=e={(v,w):f.var() for v in range(n) for w in range(v+1,n)}
        self.ad=d=[f.var() for _ in range(n-1)]+[-1]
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
                if h==F: continue
                for w in range(v+1,n):
                    g=im[v,w,h]
                    if g!=-1:
                        inc[w,g].append(A(P[v,h],move[v,w,h]))
                        allinc[w,g].append(A(R[v,h],e[v,w]))

        # Extremal-witness reduction. Hardening an arena (deleting an Adam
        # edge or adding an Eve edge) cannot create a two-state winning
        # controller. Harden while preserving the unrestricted win. Also
        # convert forced Adam vertices to Eve. This terminates: conversions
        # are finite, and between conversions every edge changes at most once.
        # At a fixed point a missing Eve edge must be bad on a canonical
        # reachable history; a present Adam edge must be uniquely good on one.
        # Otherwise the old policy up to v and a winning continuation after v
        # still win after the hardening, since v cannot recur.
        for v in range(n-1):
            ws=range(v+1,n); hs=[h for h in U[v] if h!=F]
            for w in ws:
                f.cs.append([-d[v],-e[v,w]]+[e[v,z] for z in ws if z!=w])
                missing=O(*(A(P[v,h],-good[v,w,h]) for h in hs))
                unique=O(*(A(P[v,h],good[v,w,h],
                             *(-goodedge[v,z,h] for z in ws if z!=w)) for h in hs))
                f.cs.extend([[d[v],e[v,w],missing],[-d[v],-e[v,w],unique]])

        # S[v,t]: exact suffix color set t on a path AFTER v to the sink.
        # h <=_v j iff every suffix completing h also completes j. This
        # preorder is preserved by taking the same enabled edge on both sides.
        S=[{} for _ in range(n)]; S[-1]={0:1}
        for v in reversed(range(n-1)):
            terms={}
            for w in range(v+1,n):
                for t,x in S[w].items():
                    terms.setdefault(t|c[w],[]).append(A(e[v,w],x))
            S[v]={t:O(*xs) for t,xs in terms.items()}
        def wide(v,T):
            if len(U[v])<8: return -1
            L={(h,j): -O(*(x for t,x in S[v].items() if (h|t)==F and (j|t)!=F))
               for h in U[v] for j in U[v] if h!=j}
            one=two=three=-1
            for h in U[v]:
                # Select one representative per maximal equivalence class.
                mx=A(T[v,h],*(-A(T[v,j],L[h,j],1 if h<j else -L[j,h])
                              for j in U[v] if j!=h))
                three=O(three,A(two,mx)); two=O(two,A(one,mx)); one=O(one,mx)
            return three
        # W representatives need only range over arena-reachable masks:
        # every live successor of a reachable representative is reachable.
        WR={key:A(x,R[key]) for key,x in W.items()}
        danger={}
        for v in reversed(range(n)):
            danger[v]=O(wide(v,WR),*(A(e[v,w],danger[w]) for w in range(v+1,n)))
        f.cs.append([O(*(A(wide(v,P),danger[v]) for v in range(n)))])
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
            a.s.conf_budget(180)
            ans=a.s.solve_limited()
            if ans is None: continue
            if not ans: return 'exhausted',count
            m=set(a.s.get_model())
            D=[[w for w in range(v+1,a.n) if a.e[v,w] in m] for v in range(a.n)]
            own=[x in m for x in a.ad[:-1]]+[False]
            win,pol=induction(a.c,a.F,D,own); assert win
            ctl,cnf=inner(a.c,a.F,D,own); count+=1
            if ctl is None:
                print('WITNESS interior word, successors (add sink loop), Adam vertices, policy:',
                      word,D,[v for v,x in enumerate(own) if x],pol,flush=True)
                print('independent RUP replay:',proof(cnf),flush=True)
                return 'WITNESS',count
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

def validate_boundary():
    # The paper's known witness must survive every reduction, not just inner().
    ns='s a1 a2 a3 a4 x a5 c1 y b4 z b5 c2 b2 b3 b1 t'.split()
    ds=['a1 a2','a3','a3 a4','x','x','a5 b4','c1','y b4','b3',
        'z','b1 b2 b5','c2','b2 b3','t','b1','t','']
    word=tuple(int(x[1:]) if x[0] in 'ab' else 0 for x in ns[1:-1])
    c,F,_,_=layout(word)
    D=[[ns.index(w) for w in row.split()] for row in ds]
    own=[x in ('c1','c2') for x in ns]
    assert induction(c,F,D,own)[0]
    ctl,cnf=inner(c,F,D,own); assert ctl is None
    changed=True; steps=0
    while changed:
        changed=False
        for v in range(len(ns)-1):
            if own[v] and len(D[v])==1:
                own[v]=False; changed=True; steps+=1
            for w in range(v+1,len(ns)):
                if own[v]!=(w in D[v]) or (own[v] and len(D[v])==1): continue
                old=D[v]
                D[v]=sorted(set(old)^{w})
                if induction(c,F,D,own)[0]: changed=True; steps+=1
                else: D[v]=old
    a=Search(word)
    try:
        ass=[e if w in D[v] else -e for (v,w),e in a.e.items()]
        ass += [d if own[v] else -d for v,d in enumerate(a.ad[:-1])]
        assert a.s.solve(assumptions=ass)
    finally: a.s.delete()
    ctl,cnf=inner(c,F,D,own); assert ctl is None
    print('positive control: fixed extremal arena passes synthesis filters; hardenings',
          steps,'RUP',proof(cnf),flush=True)

start=monotonic()
validate_boundary()
def batch(k,r,end,limit,seed,hard_first=False):
    ws=list(words(k,r)); hard=[]
    for w in ws:
        size=max(map(len,layout(w)[2]))
        if size>=8: hard.append((size,w))
    Random(seed).shuffle(hard)
    if hard_first: hard.sort(key=lambda t:-t[0])
    ctr=Counter(); count=0; missed=[]
    for size,w in hard:
        now=monotonic()
        if now>=start+end: break
        status,n=search(w,min(start+end,now+limit))
        ctr[status]+=1; count+=n
        if status=='WITNESS': raise SystemExit
        if status=='timeout': missed.append(''.join(map(str,w)))
    print('k,r',k,r,'orders',len(ws),'static exhaustion',len(ws)-len(hard),
          'synthesis',dict(ctr),'unattempted',len(hard)-sum(ctr.values()),
          'inner tests',count,'timeout examples',missed[:8],
          'elapsed',round(monotonic()-start,2),flush=True)

batch(4,2,155,1.3,8042,True)
batch(3,4,185,0.65,8043)
batch(4,3,272,1.4,8044)
```
