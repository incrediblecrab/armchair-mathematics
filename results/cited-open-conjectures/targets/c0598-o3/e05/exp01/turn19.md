```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Final verification: SAT suggests impossible type populations, but no
# negative SAT answer is used until a separate finite branching proof
# checks it against the original clauses. Positive answers only leave
# more options for the robber. No previously eliminated masks are inputs.
start = time.monotonic()
stats = Counter()
E = list(C(range(4), 2))
O = [tuple(i for i in range(4) if i != d) for d in range(4)]
ES = {'P4': [(0,1),(1,2),(2,3)], 'paw': [(0,1),(1,2),(2,0),(0,3)],
      'diamond': E[:-1], 'K4': E, 'claw': [(0,1),(0,2),(0,3)],
      'C4': [(0,1),(1,2),(2,3),(3,0)]}

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u

def graph(n,edges):
    a=[0]*n
    for i,j in edges:a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)

def code(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(C(q,2)))

def path(a):
    deg=sorted(x.bit_count() for x in a)
    if deg!=[1,1]+[2]*(len(a)-2):return False
    v=1
    while True:
        u=v
        for i in bits(v):u|=a[i]
        if u==v:return v==(1<<len(a))-1
        v=u

def induced(a,q):
    return tuple(sum(((a[i]>>j)&1)<<k for k,j in enumerate(q)) for i in q)

# A sharp example, with the full graph used independently for both tests.
def sharp():
    vs=list(C(range(5),2))
    a=graph(10,[(i,j) for i,j in C(range(10),2) if set(vs[i]).isdisjoint(vs[j])])
    cl=[v|1<<i for i,v in enumerate(a)]
    D=list(bits(cl[0]))
    assert len(D)==4 and all(any(cl[v]>>x&1 for v in D) for x in range(10))
    print("Petersen, core", [vs[i] for i in D], "P5/P6 vertex-subset counts",
          [sum(path(induced(a,q)) for q in C(range(10),k)) for k in (5,6)],flush=True)
    for k in (2,3):
        cs=list(CR(range(10),k));ix={c:i for i,c in enumerate(cs)}
        moves=[{ix[tuple(sorted(t))] for t in product(*(bits(cl[i]) for i in c))}
               for c in cs]
        L=[sum(1<<r for r in range(10) if not any(cl[i]>>r&1 for i in c)) for c in cs]
        counts=[]
        while True:
            counts.append(sum(w.bit_count() for w in L))
            R=[sum(1<<r for r in range(10) if cl[r]&w) for w in L];N=[]
            for w,ds in zip(L,moves):
                for j in ds:w&=R[j]
                N.append(w)
            if L==N:break
            L=N
        print(" ",k,"cops, state counts",counts,"openings covered",sum(map(bool,L)),"/",len(L))
sharp()

class Presence:
    def __init__(self,no):
        self.n=len(no);self.forbid=no.copy();self.rules={};self.false=0;self.dead=False
        self.s=Solver(name="g4")
        for i,m in enumerate(no):
            for j in bits(m):
                self.forbid[j]|=1<<i
                self.s.add_clause([-i-1,-j-1])
    def add(self,i,mask):
        g=0 if i<0 else 1<<i
        if mask&g:return
        group=self.rules.setdefault(g,set())
        if mask in group:return
        group.add(mask)
        self.s.add_clause(([-i-1] if g else [])+[x+1 for x in bits(mask)])
    def unsatproof(self,t,f):
        stats["proof nodes"]+=1
        while True:
            t0,f0=t,f
            for i in bits(t):f|=self.forbid[i]
            if t&f:return True
            choice=None;size=self.n+1
            for g,rules in self.rules.items():
                if g&f:continue
                active=not g or bool(g&t)
                for w in rules:
                    if w&t:continue
                    cand=w&~f
                    if not cand:
                        if active:return True
                        f|=g;break
                    if not active:continue
                    if not cand&(cand-1):
                        t|=cand
                    elif cand.bit_count()<size:
                        choice=cand;size=cand.bit_count()
            if t&f:return True
            if (t0,f0)==(t,f):break
        if choice is None:return False  # set every unspecified variable false
        stats["proof splits"]+=1
        while choice:
            u=choice&-choice;choice^=u
            if not self.unsatproof(t|u,f):return False
            f|=u
        return True
    def possible(self,i=-1):
        bit=0 if i<0 else 1<<i
        if self.dead or bit&self.false:return False
        if self.s.solve(assumptions=[] if i<0 else [i+1]):return True
        assert self.unsatproof(bit,self.false), "unverified negative SAT answer"
        stats["verified negative queries"]+=1
        if bit:self.false|=bit
        else:self.dead=True
        return False
    def close(self):self.s.delete()

def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

def extend(a,t):
    b=len(a)
    return tuple(m|(((t>>i)&1)<<b) for i,m in enumerate(a))+(t,)

# Generate the forbidden tables by the degree-and-connectivity
# characterization, independently of generating paths by permutation.
F=np.zeros((1024,32),bool);F2=np.zeros((2,64,16,16),bool);F6=set()
ee=list(C(range(6),2))
for h in range(1<<15):
    if h.bit_count()!=5:continue
    a=graph(6,[ee[i] for i in bits(h)])
    if not path(a):continue
    F6.add(h);F[code(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,code(a,range(4)),a[4]&15,a[5]&15]=1
assert len(F6)==360
names={code(graph(4,ee),p):name for name,ee in ES.items() for p in permutations(range(4))}

@lru_cache(None)
def cops(b):
    s=list(CR(range(b),3));return s,{c:i for i,c in enumerate(s)}

@lru_cache(maxsize=4800)
def projection(b,q):
    t=np.arange(1<<b,dtype=np.int32)
    return sum(((t>>v)&1)<<j for j,v in enumerate(q))

def board(a):
    b=len(a);cs,ix=cops(b)
    ok=np.arange(1<<b)&15!=0
    for q in C(range(b),5):
        h=code(a,q)
        if F[h].any():ok&=~F[h,projection(b,q)]
    T=np.flatnonzero(ok);n=len(T);f=(1<<n)-1;fp=(1<<b)-1;full=fp|f<<b
    P=np.full((2,n,(n+7)//8),255,np.uint8)
    for q in C(range(b),4):
        ff=F2[:,code(a,q)]
        if ff.any():
            u=projection(b,q)[T]
            P&=~np.packbits(ff[:,:,u],axis=2,bitorder="little")[:,u,:]
    rows=[[int.from_bytes(x.tobytes(),"little")&f for x in rr] for rr in P]
    op=[v|(pack((T>>i)&1)<<b) for i,v in enumerate(a)]
    op += [int(t)|(v<<b) for t,v in zip(T,rows[1])]
    cl=[v|1<<i for i,v in enumerate(op)]
    moves=[tuple({ix[tuple(sorted(t))] for t in product(*(bits(a[i]|1<<i) for i in c))})
           for c in cs]
    Q=[]
    for q in C(range(b),4):
        kind=names.get(code(a,q))
        if not kind:continue
        anti=full
        for i in q:anti&=~cl[i]
        if anti&fp:continue
        priv=[];qm=sum(1<<v for v in q)
        for i in q:
            w=op[i]&~qm
            for j in q:
                if i!=j:w&=~cl[j]
            priv.append((ix[tuple(v for v in q if v!=i)],w))
        Q.append((kind,anti,priv))
    no=[f&~(rows[0][i]|rows[1][i])&~((1<<(i+1))-1) for i in range(n)]
    return a,T,op,cl,moves,Q,no

def analyze(G,req,al,exc,parent=None,previous=None):
    a,T,op,cl,M,Q,no=G;b=len(a);fp=(1<<b)-1;full=fp|al<<b;cs,ix=cops(b)
    L=[full&~(cl[i]|cl[j]|cl[k]) for i,j,k in cs]
    if parent is not None:
        ot,cap=parent;m=b-1;low=(1<<m)-1;ids={int(t):j for j,t in enumerate(ot)}
        im=np.array(list(range(m))+[m+ids[a[-1]]]+[m+ids[int(t)&low] for t in T])
        for c,w in zip(cops(m)[0],cap):
            u=np.unpackbits(np.frombuffer(w.to_bytes((m+len(ot)+7)//8,"little"),np.uint8),
                            bitorder="little")
            L[ix[c]] &= pack(u[im])
    if previous is not None:L=[x&y for x,y in zip(L,previous)]
    rq=[(ix[c],r) for c,r in req]
    while all(L) and all(L[i]>>r&1 for i,r in rq):
        pre={}
        for m in set(L):
            v=0
            for j in bits(m):v|=cl[j]
            pre[m]=v
        R=[pre[m] for m in L];U=L.copy()
        for i,ds in enumerate(M):
            w=L[i]
            for j in ds:
                w&=R[j]
                if not w:break
            U[i]=w
        if U==L:break
        L=U
    else:return None,{0:None}
    needs={}
    def need(c,m):
        if m&fp:return
        s=m>>b
        if s not in needs or needs[s] is None:needs[s]=c
    for c,w in zip(cs,L):need(c,w)
    for i,r in rq:
        for j in M[i]:need(cs[j],cl[r]&L[j])
    for i,j in permutations(range(b),2):need(None,full&op[i]&~cl[j])
    for kind,anti,priv in Q:
        anti&=full
        if kind in exc:need(None,anti);continue
        V=[w&L[i] for i,w in priv]
        while all(V):
            U=[sum(1<<x for x in bits(v) if all(i==j or op[x]&w for j,w in enumerate(V)))
               for i,v in enumerate(V)]
            if U==V:break
            V=U
        if not all(V):need(None,anti)
        else:
            for v in V:need(None,anti|v)
    return L,needs

def tree(G,req,exc,depth=0,parent=None):
    if time.monotonic()-start>270:return False
    stats["tree nodes"]+=1;a,T=G[:2];allow=(1<<len(T))-1;L=None
    s=Presence(G[-1])
    try:
        for it in range(5):
            L,N=analyze(G,req,allow,exc,parent,L)
            if 0 in N:return True
            for w in N:s.add(-1,w)
            if not s.possible():return True
            if it==4:break
            new=sum(1<<i for i in bits(allow) if s.possible(i))
            if new==allow:break
            allow=new
        if not N or depth>=5:return False
        best=None
        for w in sorted(N,key=int.bit_count)[:80]:
            c=N[w];v=sum(1<<i for i in bits(w) if s.possible(i))
            key=(v.bit_count(),0 if c in O else 1 if c is not None else 2)
            if best is None or key<best[0]:best=key,c,v
            if key==(1,0):break
    finally:s.close()
    _,c,v=best
    for j in bits(v):
        nr=req+(((c,len(a)),) if c is not None else ())
        if not tree(board(extend(a,int(T[j]))),nr,exc,depth+1,(T,L)):return False
    return True

def conditional(G,req,exc):
    a,T=G[:2];n=len(T);ids0={int(t):j for j,t in enumerate(T)}
    low=(1<<len(a))-1;cache={};kids={};allow=(1<<n)-1;s=Presence(G[-1])
    def test(B,j,parent):
        TT=B[1];ids=[ids0[int(t)&low] for t in TT]
        al=sum(1<<i for i,k in enumerate(ids) if allow>>k&1)
        L,N=analyze(B,req,al,exc,parent,cache.get(j))
        for w in N:
            v=0
            for i in bits(w):v|=1<<ids[i]
            s.add(j,v)
        if L is not None:cache[j]=L
        return L
    try:
        for _ in range(6):
            L=test(G,-1,None)
            if not s.possible():return True
            for j in bits(allow):
                if time.monotonic()-start>270:return False
                if not s.possible(j):continue
                if j not in kids:
                    kids[j]=board(extend(a,int(T[j])));stats["conditional children"]+=1
                K=test(kids[j],j,(T,L))
                if not s.possible():return True
                if K is not None:
                    for i,c in enumerate(cops(len(a))[0]):
                        if not K[cops(len(a)+1)[1][c]]>>len(a)&1:
                            L[i]&=~(1<<(len(a)+j))
            allow=sum(1<<i for i in bits(allow) if s.possible(i))
        return False
    finally:s.close()

def jobs(name):
    ce=ES[name];core=graph(4,ce)
    aut=[p for p in permutations(range(4)) if code(core,p)==code(core,range(4))]
    out={}
    for h in range(64):
        sat=graph(4,[e for j,e in enumerate(E) if h>>j&1])
        if name in ('C4','K4'):
            pairs=[(0,2),(1,3)] if name=='C4' else [(0,1),(2,3)]
            if not all(sat[i]>>j&1 for i,j in pairs):continue
        else:
            d={'P4':1,'paw':0,'diamond':2,'claw':0}[name]
            if sat[d].bit_count()!=3:continue
        g=min(code(sat,p) for p in aut)
        if g in out:continue
        a=graph(8,ce+[(i,4+i) for i in range(4)]+
                [(4+i,4+j) for k,(i,j) in enumerate(E) if g>>k&1])
        if all(code(a,q) not in F6 for q in C(range(8),6)):out[g]=a
    return out

exc=set();req=tuple(zip(O,range(4,8)))
for name in ES:
    roots=jobs(name);passed=[]
    for h,a in sorted(roots.items()):
        G=board(a)
        use_cond=name in ('claw','C4') or (name,h)==('diamond',43)
        ok=conditional(G,req,exc) if use_cond else tree(G,req,exc)
        if ok:passed.append(h)
    print(name,"independently verified exclusions",passed,"of",sorted(roots),flush=True)
    if len(passed)==len(roots):exc.add(name)
print("order-independent verified core exclusions",sorted(exc),dict(stats),
      "seconds",round(time.monotonic()-start,1),flush=True)
```
