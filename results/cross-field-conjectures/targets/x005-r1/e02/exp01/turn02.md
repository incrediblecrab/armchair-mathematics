```python
from pathlib import Path
from tempfile import mkdtemp
src = r'''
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
    def a(self,*xs):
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
    def o(self,*xs): return -self.a(*(-i for i in xs))
    def req(self,x): self.cs.append([x])

def members(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x-=b
@lru_cache(None)
def lattice(U,F):
    # A belief is a downward-closed subset of the live masks at this vertex.
    # Mask F never belongs to a safe belief. Store the belief as a bit set.
    B={0}
    for h in U:
        if h==F: continue
        cone=sum(1<<j for j in U if j&h==j)
        B.update([x|cone for x in B])
    order=sorted(B,key=lambda x:(-x.bit_count(),-x))
    covers={x:[x|(1<<h) for h in U if not x&(1<<h) and x|(1<<h) in B]
            for x in order}
    return order,covers

class Layout:
    def __init__(self,word):
        self.word=tuple(word); k=max(word); self.F=F=(1<<k)-1
        self.c=c=[0]+[1<<(x-1) if x else 0 for x in word]+[0]; self.n=n=len(c)
        first={b:c.index(b) for b in sorted(set(c)-{0})}
        last={b:n-1-c[::-1].index(b) for b in first}
        self.U=U=[]; self.base=base=[]
        for v in range(n):
            b=c[v]|sum(i for i in first if last[i]<=v)
            active=sum(i for i in first if first[i]<v<last[i])
            U.append(tuple(b|h for h in range(F+1) if not h&~active))
            base.append(b)
        self.wide=[v for v in range(n) if len(U[v])>=8]
        self.im={}
        for v in range(n):
            for w in range(v+1,n):
                self.im[v,w]={h:(-1 if base[w]&~(h|c[w]) else h|c[w]) for h in U[v]}
    def belief_image(self,v,w,B):
        # Down-close the surviving image: winning from a mask also wins from
        # any subset. An already missed past-only color needs no further state.
        gs={self.im[v,w][h] for h in members(B)}-{-1}
        if self.F in gs: return -1
        return sum(1<<j for j in self.U[w] if any(j&h==j for h in gs))

class Search(Layout):
    def __init__(self,word):
        super().__init__(word)
        n=self.n; U=self.U; F=self.F; f=self.f=Gates(); A,O=f.a,f.o
        self.e=e={(v,w):f.var() for v in range(n) for w in range(v+1,n)}
        self.ad=d=[f.var() for v in range(n-1)]+[-1]
        W={}; move={}
        for v in reversed(range(n)):
            ws=list(range(n-1,v,-1))
            if ws: f.req(O(*(e[v,w] for w in ws)))
            for h in U[v]:
                if h==F: W[v,h]=-1; continue
                prev=-1; ea=[]
                for w in ws:
                    g=W.get((w,self.im[v,w][h]),1)
                    move[v,w,h]=A(e[v,w],O(-d[v],A(g,-prev)))
                    prev=O(prev,A(e[v,w],g))
                    ea.append(O(-e[v,w],g))
                W[v,h]=A(O(-d[v],prev),O(d[v],A(*ea)))
        f.req(W[0,0])
        inc={(v,h):[] for v in range(n) for h in U[v]}; inc[0,0]=[1]; P={}
        for v in range(n):
            for h in U[v]:
                P[v,h]=O(*inc[v,h])
                if h==F: continue
                for w in range(v+1,n):
                    g=self.im[v,w][h]
                    if g!=-1: inc[w,g].append(A(P[v,h],move[v,w,h]))
        self.P=P
        def wide(v,T):
            if v not in self.wide: return -1
            X={h:A(T[v,h],*(-T[v,j] for j in U[v] if j!=h and (h&j)==h)) for h in U[v]}
            return O(*(A(X[a],X[b],X[c]) for a,b,c in combinations(U[v],3)
                       if a&b not in (a,b) and a&c not in (a,c) and b&c not in (b,c)))
        danger={}
        for v in reversed(range(n)):
            danger[v]=O(wide(v,W),*(A(e[v,w],danger[w]) for w in range(v+1,n)))
        f.req(O(*(A(wide(v,P),danger[v]) for v in self.wide)))
        self.bi={}
        self.s=Glucose3(bootstrap_with=f.cs); self.sent=len(f.cs)
    def sync(self):
        self.s.append_formula(self.f.cs[self.sent:]); self.sent=len(self.f.cs)
    def portfolio(self,caps=None):
        # J[v,B]: one of two available suffix policies serves ALL histories B.
        # T before truncation allows one fresh policy using the chosen suffix
        # slots. At a narrow vertex its maximal feasible beliefs number <=2:
        # the lattice of ideals of a 2-dimensional Boolean cube has width 2.
        f=self.f; A,O=f.a,f.o; n=self.n; F=self.F; J={}
        for v in reversed(range(n)):
            order,covers=lattice(self.U[v],F)
            T={0:1}
            for B in order:
                if B==0: continue
                es=[]; alls=[]
                for w in range(v+1,n):
                    key=v,w,B
                    if key not in self.bi: self.bi[key]=self.belief_image(v,w,B)
                    g=self.bi[key]; ok=J.get((w,g),-1)
                    es.append(A(self.e[v,w],ok)); alls.append(O(-self.e[v,w],ok))
                T[B]=A(O(-self.ad[v],O(*es)),O(self.ad[v],A(*alls)))
            if v not in self.wide:
                J.update({(v,B):T[B] for B in order}); continue
            maximal={B:A(T[B],*(-T[C] for C in covers[B])) for B in order}
            selected={}; pick0={}
            for q in (0,1):
                cap=0 if caps is None else caps[v,q]
                seq=sorted(order,key=lambda B:(-(B&cap).bit_count(),-B.bit_count(),-B))
                prior=-1
                for B in seq:
                    feasible=A(maximal[B],-pick0[B]) if q else maximal[B]
                    take=A(feasible,-prior); prior=O(prior,feasible)
                    if not q: pick0[B]=take; selected[B]=take
                    else: selected[B]=O(selected[B],take)
            for B in order:
                J[v,B]=O(selected[B],*(J[v,C] for C in covers[B]))
        f.req(-J[0,1]); self.sync()
    def cut(self,pick,bit,safe):
        A,O=self.f.a,self.f.o; n=self.n; bad={}; ok={}
        for v in reversed(range(n)):
            for q in (0,1):
                ws=sorted(range(v+1,n),key=lambda w:(w!=pick.get((v,q)),-w))
                prior=-1; edge={}
                for w in ws:
                    edge[w]=A(self.e[v,w],O(-self.ad[v],-prior)); prior=O(prior,self.e[v,w])
                for h in self.U[v]:
                    bad[v,q,h]=1 if h==self.F else O(*(A(edge[w],bad.get(
                        (w,bit.get((v,w,q),q),self.im[v,w][h]),-1)) for w in ws))
                good={}
                for w in ws:
                    g=self.belief_image(v,w,safe[v,q])
                    good[w]=1 if g==0 else O(*(ok[w,t] for t in (0,1) if g>=0 and not g&~safe[w,t]))
                ok[v,q]=1 if not safe[v,q] else A(
                    O(-self.ad[v],O(*(A(self.e[v,w],good[w]) for w in ws))),
                    O(self.ad[v],A(*(O(-self.e[v,w],good[w]) for w in ws))))
        self.f.req(bad[0,0,0]); self.f.req(-ok[0,0]); self.sync()

def inner(a,D,own):
    # Independent SAT instance on ordinary masks reachable in the arena,
    # not the normalized mask lattice used for synthesis.
    f=Gates(); n=a.n; F=a.F
    H=[set() for _ in D]; H[0].add(0)
    for v in range(n):
        for w in D[v]: H[w].update(h|a.c[w] for h in H[v])
    R={(v,q,h):f.var() for v in range(n) for q in (0,1) for h in sorted(H[v])}
    f.req(R[0,0,0]); move={}; bit={}
    for (v,q,h),x in R.items():
        if h==F: f.req(-x)
    for v in range(n-1):
        for q in (0,1):
            if own[v]:
                choices=[f.var() for w in D[v]]
                f.cs.append(choices); f.cs.extend([[-x,-y] for x,y in combinations(choices,2)])
                move.update({(v,q,w):x for w,x in zip(D[v],choices)})
            for w in D[v]:
                b=bit[v,w,q]=f.var(); e=move.get((v,q,w),1)
                for h in H[v]:
                    pre=[-R[v,q,h],-e]; g=h|a.c[w]
                    f.cs.extend([pre+[b,R[w,0,g]],pre+[-b,R[w,1,g]]])
    with Glucose3(bootstrap_with=f.cs) as s:
        if not s.solve(): return None,f.cs
        model=set(s.get_model())
    pick={(v,q):next(w for w in D[v] if move.get((v,q,w),1) in model)
          for v in range(n-1) for q in (0,1)}
    bit={key:int(b in model) for key,b in bit.items()}
    T={}
    for v in reversed(range(n)):
        for q in (0,1):
            ws=[pick[v,q]] if own[v] and D[v] else D[v]
            T[v,q]={h for h in range(F) if all((h|a.c[w]) in T[w,bit[v,w,q]] for w in ws)}
    assert 0 in T[0,0]
    safe={(v,q):sum(1<<h for h in a.U[v] if h in T[v,q]) for v,q in T}
    return (pick,bit,safe),None

def policy(a,D,own):
    W={}; pol={}
    for v in reversed(range(a.n)):
        for h in range(a.F+1):
            gs=[w for w in D[v] if W[w,h|a.c[w]]]
            W[v,h]=h!=a.F and (not D[v] or (bool(gs) if own[v] else len(gs)==len(D[v])))
            if own[v] and W[v,h]: pol[v,h]=gs[0]
    assert W[0,0]; return pol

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
                rem=[x for x in d if -x not in vals]
                if not rem: conflict=True; break
                if len(rem)==1: vals.add(rem[0]); change=True
            if not change: break
        assert conflict
        db.append(C); count+=1
    return count,sha256('\n'.join(lines).encode()).hexdigest()

def search(word,deadline,greedy=True):
    a=Search(word); count=0
    try:
        if greedy: a.portfolio()
        while monotonic()<deadline:
            a.s.conf_budget(180)
            ans=a.s.solve_limited()
            if ans is None: continue
            if not ans: return 'exhausted',count
            m=set(a.s.get_model())
            D=[[w for w in range(v+1,a.n) if a.e[v,w] in m] for v in range(a.n)]
            own=[x in m for x in a.ad[:-1]]+[False]
            pol=policy(a,D,own); controller,cnf=inner(a,D,own); count+=1
            if controller is None:
                print('WITNESS',word,D,[v for v,x in enumerate(own) if x],pol,flush=True)
                print('proof',proof(cnf),flush=True); return 'WITNESS',count
            a.cut(*controller)
            if greedy and count in (1,5,16): a.portfolio(controller[2])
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

def control():
    names='s a1 a2 a3 a4 x a5 c1 y b4 z b5 c2 b2 b3 b1 t'.split()
    successors=['a1 a2','a3','a3 a4','x','x','a5 b4','c1','y b4','b3',
                'z','b1 b2 b5','c2','b2 b3','t','b1','t','']
    word=tuple(int(x[1:]) if x[0] in 'ab' else 0 for x in names[1:-1])
    a=Layout(word); D=[[names.index(w) for w in row.split()] for row in successors]
    own=[x in ('c1','c2') for x in names]
    policy(a,D,own); result,cnf=inner(a,D,own); assert result is None
    print('five-color positive control: independently replayed RUP',proof(cnf),flush=True)
'''
p=Path(mkdtemp(prefix="arena_cegis_"))/"engine.py"
p.write_text(src)
print("engine",str(p),flush=True)
exec(compile(src,str(p),"exec"))
control()
start=monotonic()
def batch(k,r,end,limit,mode,seed=10):
    ws=list(words(k,r)); hard=[w for w in ws if Layout(w).wide]
    rng=Random(seed); rng.shuffle(hard)
    if mode=='central':
        hard.sort(key=lambda w:-max(map(len,Layout(w).U)))
    stats=Counter(); count=0; missed=[]
    for w in hard:
        now=monotonic()
        if now>=start+end: break
        status,n=search(w,min(now+limit,start+end)); count+=n; stats[status]+=1
        if status=='WITNESS': raise SystemExit
        if status=='timeout': missed.append(''.join(map(str,w)))
    print('k,r',k,r,'orders',len(ws),'width-pruned',len(ws)-len(hard),
          'CEGIS',dict(stats),'unchecked',len(hard)-sum(stats.values()),'arena SAT tests',count,
          'timeout examples',missed[:8],'elapsed',round(monotonic()-start,2),flush=True)
batch(3,3,52,1.3,'shuffle')
batch(4,1,180,4,'central')
batch(4,2,272,2,'shuffle')
```
