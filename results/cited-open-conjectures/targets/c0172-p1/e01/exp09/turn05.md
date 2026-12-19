```python
from itertools import product, combinations
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Minisat22

H,A,B,C,D,X,Y=range(7)
def edge(a,b): return tuple(sorted((a,b)))
def cyc(p): return {edge(p[i-1],p[i]) for i in range(len(p))}
def tri(p):
    if len(p)<=3: return [frozenset()]
    return sorted({frozenset((a|b|{edge(p[0],p[i]),edge(p[i],p[-1])})-cyc(p))
                   for i in range(1,len(p)-1) for a in tri(p[:i+1]) for b in tri(p[i:])},
                  key=lambda z:sorted(z))
E={}; N={}; split={}
def tile(t,e,s=None):
    E[t]=e; split[t]=s
    N[t]={i:{b if a==i else a for a,b in e if i in (a,b)}
          for i in set().union(*map(set,e))}
    return t
core=cyc((H,A,C))
I=[tile('G',core),tile('E',core|cyc((A,C,X))),
   tile('TL',core|cyc((A,C,B))),tile('TR',core|cyc((A,C,D)))]
q=(A,C,D,B)
Q=[tile(f'Q{i}{ear}',core|cyc(q)|di|(cyc((B,D,Y)) if ear else set()))
   for i,di in enumerate(tri(q)+[frozenset(edge(v,X) for v in q)])
   for ear in (0,1)]
I+=Q[::2]
q=(A,C,D,X,B)
P=[tile(f'P{i}',core|cyc(q)|di) for i,di in enumerate(tri(q))]
S=[]
for l,r in product(range(2),repeat=2):
    q=(H,)+((B,) if l else ())+(A,C)+((D,) if r else ())
    for i,di in enumerate(tri(q)): S.append(tile(f'S{l}{r}{i}',cyc(q)|di,(l,r)))
@lru_cache(None)
def legal(u,v):
    return split[u] is None or (split[u][1]==split[v][0] and not
           (split[u][1] and edge(H,C) in E[u] and edge(H,A) in E[v]))
@lru_cache(None)
def req(u,v):
    out=[]
    for x in (A,B):
        a,b=N[u].get(x+2,set()),N[v].get(x,set())
        out.append(min(3,len(a)+len(b)-int(H in a and H in b)-int(5-x in a and 3-x in b)))
    return tuple(out)
def mask(cs): return sum({1<<c for c in cs})
def canon(w): return min(w[i:]+w[:i] for i in range(len(w)))
def words(alpha,n):
    def go(w):
        if len(w)==n:
            if legal(w[-1],w[0]) and w==canon(w): yield w
        else:
            for t in alpha:
                if not w or t>=w[0] and legal(w[-1],t): yield from go(w+(t,))
    yield from go(())
def exclude(f,w):
    if f=='I': return set(w)=={'G'} or (len(w)%4==0 and set(w)<=set(Q))
    if f=='Q': return len(w)%4==0
    return f=='S' and set(w)=={'S000'}

class CSP:
    def __init__(self):
        self.s=Minisat22(); self.v={}; self.cons=set()
    def atom(self,k):
        if k not in self.v:
            b=1+4*len(self.v); self.v[k]=b
            self.s.add_clause(list(range(b,b+4)))
            for x,y in combinations(range(b,b+4),2): self.s.add_clause([-x,-y])
        return self.v[k]
    def need(self,nb,k):
        nb=tuple(sorted(set(nb)))
        if k<=1 or (nb,k) in self.cons: return
        self.cons.add((nb,k))
        for sub in combinations(range(4),k-1):
            self.s.add_clause([x+j for x in nb for j in range(4) if j not in sub])
    def model(self):
        if not self.s.solve(): return None
        pos=set(self.s.get_model())
        return {b:next(j for j in range(4) if b+j in pos) for b in self.v.values()}

def direct(w):
    n=len(w); g=defaultdict(set)
    def vid(i,x):
        if x==0: return 0
        if x<=4: return 1+2*((i+(x>=3))%n)+int(x%2==0)
        return 1+2*n+2*i+(x-5)
    for i,t in enumerate(w):
        for x,y in E[t]:
            a,b=vid(i,x),vid(i,y); g[a].add(b); g[b].add(a)
    c=CSP()
    try:
        vs={v:c.atom(v) for v in g}; c.s.add_clause([vs[0]])
        for nb in g.values(): c.need((vs[j] for j in nb),min(3,len(nb)))
        m=c.model()
        if m is None:
            print('UNSAT exact neighborhood CNF',w,'N=',sorted((v,sorted(nb)) for v,nb in g.items()),
                  'vars',4*len(vs),'constraints',len(c.cons),flush=True)
            raise SystemExit
        assert all(mask(m[vs[j]] for j in nb).bit_count()>=min(3,len(nb)) for nb in g.values())
    finally: c.s.delete()

for f,alpha in [('I',I),('Q',Q),('P',P),('S',S)]:
    result=[]
    for n in (3,4,5):
        orbits=rooted=0
        for w in words(alpha,n):
            if exclude(f,w): continue
            direct(w); orbits+=1; rooted+=len({w[i:]+w[:i] for i in range(n)})
        result.append((n,orbits,rooted))
    print('small exhaustive (n,rotation classes,rooted words)',f,result,flush=True)

# Try to cover the quadrilateral belt with a particularly simple uniform
# certificate: hub and *every* private vertex zero, only seam colors vary.
arcs=[]
for a,b,c,d in product(range(4),repeat=4):
    cols=(0,a,b,c,d,0,0)
    mm={t:{x:mask(cols[j] for j in nb) for x,nb in N[t].items()} for t in Q}
    if not all(mm[t][x].bit_count()>=min(3,len(nb))
               for t in Q for x,nb in N[t].items() if x>=5): continue
    arcs.append(((a,b,c,d),mm,(1<<a)|(1<<c)))
nexts=[]
for s,m,h in arcs:
    nexts.append([j for j,(z,p,_) in enumerate(arcs) if s[2:]==z[:2]
                  and all((m[u][x+2]|p[v][x]).bit_count()>=req(u,v)[x-1]
                          for u in Q for v in Q for x in (A,B))])
targets={n for n in range(6,30) if n%4}
found={}; pump=None
for k in sorted(range(len(arcs)),key=lambda i:-len(nexts[i])):
    dp={(k,0):()}; here={}
    for n in range(1,30):
        nd={}
        for (u,h),path in dp.items():
            for v in nexts[u]:
                key=v,h|arcs[v][2]
                if key not in nd: nd[key]=path+(v,)
        dp=nd
        if not dp: break
        if n not in targets: continue
        path=next((p for (v,h),p in dp.items() if v==k and h.bit_count()>=3),None)
        if path:
            seq=tuple(arcs[v][0][:2] for v in path)
            z=(''.join(str(a) for a,b in seq),''.join(str(b) for a,b in seq))
            found.setdefault(n,z); here[n]=z
    if 6 in here and 7 in here and pump is None: pump=(arcs[k][0],here[6],here[7])
    if set(found)==targets and pump: break
print('Q zero-private universal cycles',sorted(found),'common 6,7 anchor and seam strings',pump,
      'exceptional lengths and seam strings',{n:found.get(n) for n in (15,17,29)},flush=True)

# These are the only n>=6 not already settled by the turn-3 Q certificates:
# <6,7>, <7,9>, and positive multiples of 10 or 11 (omit 4 | n).
for n in sorted({15,17,29}-set(found)):
    c=CSP()
    try:
        hub=c.atom('hub'); c.s.add_clause([hub]); V={}
        for i in range(n):
            for t in Q:
                for x in N[t]:
                    key=('s',(i+int(x>=3))%n,1+int(x%2==0)) if 1<=x<=4 else ('p',i,t,x)
                    V[i,t,x]=hub if x==H else c.atom(key)
        def local(i,t,x): return [V[i,t,j] for j in N[t][x]]
        for i in range(n):
            j=(i+1)%n
            for u in Q:
                for x in N[u]:
                    if x>=5: c.need(local(i,u,x),min(3,len(N[u][x])))
                for v in Q:
                    for x in (A,B): c.need(local(i,u,x+2)+local(j,v,x),req(u,v)[x-1])
        hn=[V[i,Q[0],A] for i in range(n)]; c.need(hn,3)
        m=c.model()
        if m is None:
            print('Q no uniform certificate at',n,flush=True); continue
        assert all(mask(m[b] for b in nb).bit_count()>=k for nb,k in c.cons)
        print('Q universal SAT table',n,'hub mask',mask(m[b] for b in hn),
              'seams',tuple(''.join(str(m[V[i,Q[0],x]]) for i in range(n)) for x in (A,B)),
              'private',{t:''.join(str(m[V[i,t,x]]) for i in range(n) for x in sorted(N[t]) if x>=5)
                         for t in Q if max(N[t])>=5},flush=True)
    finally: c.s.delete()

# After the three certified spoke anchors S000,S010,S011 are removed, an
# unsplit seam cannot be followed by anything. Only all-split cycles remain.
alpha=[s for s in S if split[s]==(1,1)]
R={}; L={}
for t in alpha:
    rows=defaultdict(set)
    for a,b,c,d in product(range(4),repeat=4):
        col=(0,a,b,c,d); mm={x:mask(col[j] for j in nb) for x,nb in N[t].items()}
        rows[a,b,mm[A],mm[B]].add(((c,d,mm[C],mm[D]),mm[H]>>1))
    R[t]=sorted({r for rr in rows.values() for r,h in rr})
    inv={r:i for i,r in enumerate(R[t])}
    L[t]={}
    for l,rr in rows.items():
        vec=[0]*8
        for r,h in rr:
            for j in range(8):
                if j&h==j: vec[j]|=1<<inv[r]
        L[t][l]=vec
@lru_cache(None)
def matrix(u,v):
    ka,kb=req(u,v); rows=[]
    for r in R[u]:
        vec=[0]*8
        for l,p in L[v].items():
            if r[:2]==l[:2] and (r[2]|l[2]).bit_count()>=ka and (r[3]|l[3]).bit_count()>=kb:
                for j in range(8): vec[j]|=p[j]
        rows.append(vec)
    return rows
@lru_cache(maxsize=180000)
def chunk(u,v,k,off,b):
    if not b: return 0
    bit=b&-b
    return matrix(u,v)[off+bit.bit_length()-1][k]|chunk(u,v,k,off,b^bit)
@lru_cache(maxsize=100000)
def image(u,v,k,bits):
    ans=off=0
    while bits:
        if bits&255: ans|=chunk(u,v,k,off,bits&255)
        off+=8;bits>>=8
    return ans
subs=[tuple(k for k in range(8) if k&j==k) for j in range(8)]
@lru_cache(maxsize=50000)
def step(u,v,vec):
    out=[]
    for j in range(8):
        bits=0
        for k in subs[j]:
            if vec[k]: bits|=image(u,v,j^k,vec[k])
        out.append(bits)
    return tuple(out)
def seeds(active,u):
    inc=[v for v in active if legal(v,u)]; out=[v for v in active if legal(u,v)]
    cand=[]
    for i,r in enumerate(R[u]):
        nz=list(dict.fromkeys(c for c in r[:2] if c))
        if nz!=list(range(1,1+len(nz))): continue
        dom=sum(1<<j for j,s in enumerate(R[u]) if s[:2]==r[:2]
                and all(s[k]&r[k]==r[k] for k in (2,3)))
        f=min(matrix(u,v)[i][0].bit_count()/len(R[v]) for v in out)
        b=min(sum(bool(z[0]&dom) for z in matrix(v,u))/len(R[v]) for v in inc)
        if f*b: cand.append((min(f,b),f*b,dom.bit_count(),i,dom))
    return sorted(cand,reverse=True)
def certified(active,u,i,dom,mem):
    dp={(u,):(1<<i,0,0,0,0,0,0,0)}; seen={}; hits=set()
    for n in range(32):
        key=frozenset(dp.items())
        if key in seen:
            a=seen[key]
            if all(j in hits for j in range(a,n)):
                first=next(j for j in range(a+1) if all(k in hits for k in range(j,a)))
                return first,sorted(j for j in hits if j<first),(a,n-a)
            return None
        seen[key]=n
        end=[v[7] for s,v in dp.items() if s[-1]==u]
        if end and all(b&dom for b in end): hits.add(n)
        nd={}
        for s,z in dp.items():
            for v in active:
                if legal(s[-1],v):
                    tail=(s+(v,))[-mem:]; r=step(s[-1],v,z)
                    if tail in nd: r=tuple(a&b for a,b in zip(nd[tail],r))
                    nd[tail]=r
        dp=nd
    return None

active=alpha[:]; deadline=monotonic()+145
while active and monotonic()<deadline:
    reach={(u,v) for u in active for v in active if legal(u,v)}
    for t in active:
        reach|={(u,v) for u in active for v in active if (u,t) in reach and (t,v) in reach}
    pruned=[u for u in active if (u,u) not in reach]
    if pruned: print('spoke letters on no remaining legal cycle',pruned,flush=True)
    active=[u for u in active if (u,u) in reach]
    if not active: break
    ans=None
    for mem,limit in ((1,6),(2,5),(3,3),(1,1000)):
        for u in active:
            for *_,i,dom in seeds(active,u)[:limit]:
                if monotonic()>deadline: break
                rec=certified(active,u,i,dom,mem)
                if rec:
                    ans=(u,R[u][i],mem,rec); break
            if ans or monotonic()>deadline: break
        if ans or monotonic()>deadline: break
    if not ans: break
    u,r,mem,(first,extra,rep)=ans
    print('spoke residual',active,'anchor',u,'right signature',r,'memory',mem,
          'ALL FROM',first,'extra',extra,'repeat',rep,flush=True)
    for n in range(6,first):
        if n not in extra:
            k=0
            for w in words(tuple(active),n):
                if u in w: direct(w); k+=1
            print('spoke gap filled by direct models',u,n,k,flush=True)
    active.remove(u)
print('spoke residual uncertified cyclic alphabet',active,flush=True)
```
