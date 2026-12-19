```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Split the 11-common-red-neighbour branch by the actual two 18-vertex
# bags. At e(T)=29 and three blue cut edges, BOTH bags must have 58
# blue edges. Two 58-edge bags also give an 89-edge case at cut size 2.
start=monotonic()
T=tuple(range(11)); ALL=2047
P6=tuple(combinations(range(6),2)); S6=tuple(permutations(range(6)))
tp=tuple(combinations(T,2))
reps=(0x29107df3e601f0,0x9107df3e701f0)
def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m^=b
def mask(it):return sum(1<<i for i in it)
def pc(m):return m.bit_count()
def graph(R):
    G=nx.Graph();G.add_nodes_from(range(len(R)))
    G.add_edges_from((i,j) for i in range(len(R)) for j in bits(R[i]) if j>i)
    return G
def perm(m,o):return mask(o[i] for i in bits(m))
def ordered(R,o):
    return not any(all(not R[i]>>j&1 for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                   for a,b,c,d,e,f in combinations(o,6))
def has_clique(R,m,k):
    if k<=0:return True
    while pc(m)>=k:
        q=m&-m;m^=q
        if has_clique(R,m&R[q.bit_length()-1],k-1):return True
    return False

types=[]
for g in reps:
    R=[0]*11
    for j,(a,b) in enumerate(tp):
        if g>>j&1:R[a]|=1<<b;R[b]|=1<<a
    G=graph(R)
    aut=[tuple(f[i] for i in T) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    maps=[tuple(perm(m,p) for m in range(2048)) for p in aut]
    oo=[]
    def visit(o,left,stab,right,four):
        if not left:oo.append(o);return
        todo=left
        while todo:
            b=todo&-todo;i=b.bit_length()-1
            todo &= ~mask({p[i] for p in stab})
            z=mask(j for j,a in enumerate(o) if not R[i]>>a&1)
            if four&(z&(z-1)):continue
            h=right&z
            visit(o+(i,),left^b,[p for p in stab if p[i]==i],right|z,
                  four|(z&((1<<max(0,h.bit_length()-1))-1)))
    visit((),ALL,aut,0,0)
    types.append((R,G,maps,oo))
assert sorted(len(z[3]) for z in types)==[207,1698]

pj=[tuple(P6.index(tuple(sorted((p[i],p[j])))) for i,j in P6) for p in S6]
@lru_cache(None)
def jperms(J,t):
    return [p for p,m in zip(S6,pj) if perm(J,m)==J and tuple(t[i] for i in p)==t]
@lru_cache(None)
def orbit(k,J,X):
    t=tuple(map(pc,X)); ps=jperms(J,t)
    return frozenset(min(tuple(ax[i] for i in p) for p in ps)
                     for ax in {tuple(m[z] for z in X) for m in types[k][2]})
def canonical(k,J,X):return min(orbit(k,J,X))

# If H has internal blue degree five anywhere, turn 11's unrooted H58
# classification applies, whether or not that vertex was an anchor.
# Extract ALL possible choices of the degree-six mark b from this H.
R58=[0]*18
def red(a,b):R58[a]|=1<<b;R58[b]|=1<<a
for h,(a,b) in enumerate(combinations(range(12),2)):
    if 0x55295ebbc15c780>>h&1:red(a,b)
for a in range(12):
    red(a,12)
    for i,z in enumerate((1792,2074,0,0,0)):
        if not z>>a&1:red(a,13+i)
red(13,14)
bags=[set(),set()]
marked=Counter()
for b in range(18):
    if pc(R58[b])!=11:continue
    core=tuple(bits(R58[b]))
    if sum(not (R58[a]>>c&1) for a,c in combinations(core,2))!=29:continue
    G=graph(R58).subgraph(core)
    for k,(_,G0,_,_) in enumerate(types):
        M=nx.isomorphism.GraphMatcher(G,G0)
        if not M.is_isomorphic():continue
        f=M.mapping
        side=tuple(i for i in range(18) if i!=b and i not in core)
        J0=mask(h for h,(i,j) in enumerate(P6) if R58[side[i]]>>side[j]&1)
        X=tuple(mask(f[i] for i in core if not R58[a]>>i&1) for a in side)
        J,t,Y=min((mask(h for h,(i,j) in enumerate(P6)
                        if R58[side[p[i]]]>>side[p[j]]&1),
                   tuple(pc(X[i]) for i in p),tuple(X[i] for i in p)) for p in S6)
        bags[k].add((J,canonical(k,J,Y)));marked[k]+=1
print("H58 with a degree-five vertex: compatible marked incidences",dict(marked),
      "bag orbits",list(map(len,bags)),flush=True)

# Otherwise every internal degree is >=6. In H=T+b+L, if J is the red
# graph on L, t_i>=d_J(i), sum(t)=8+e(J). Also a red L-pair covers
# the T red edges, a red triple covers T, and b rules out blue K5 in L.
shapes=[];seen=set()
for J in range(1,1<<15):
    if J in seen:continue
    imgs=[perm(J,p) for p in pj];seen.update(imgs)
    es={P6[i] for i in bits(J)}
    if len(es)>8:continue
    if any(all(z in es for z in combinations(q,2)) for q in combinations(range(6),4)):continue
    if any(all(z not in es for z in combinations(q,2)) for q in combinations(range(6),5)):continue
    d=[sum(i in e for e in es) for i in range(6)]
    tri=[q for q in combinations(range(6),3) if all(z in es for z in combinations(q,2))]
    aut=[p for p,j in zip(S6,imgs) if j==J]
    for k,(R,G,mp,o) in enumerate(types):
        tau=11-max(map(len,nx.find_cliques(nx.complement(G))))
        def visit(t,left):
            i=len(t)
            if i==6:
                if not left and min(tuple(t[i] for i in p) for p in aut)==t:
                    shapes.append((k,J,t))
                return
            for z in range(d[i],min(9,left-sum(d[i+1:]))+1):
                tt=t+(z,)
                if all(b!=i or tt[a]+tt[b]>=tau for a,b in es) and all(
                    c!=i or tt[a]+tt[b]+tt[c]>=11 for a,b,c in tri):
                    visit(tt,left-z)
        visit((),8+len(es))
print("H58 minimum-six degree-vector cases",len(shapes),
      "by T type / red L edge count",dict(Counter((k,pc(J)) for k,J,t in shapes)),
      "seconds",round(monotonic()-start,1),flush=True)

ONE=101
class Fml:
    def __init__(self):self.n=ONE;self.cs=[[ONE]];self.mem={}
    def new(self):self.n+=1;return self.n
    def add(self,*l):
        if ONE not in l:self.cs.append([z for z in l if z!=-ONE])
    def AND(self,l):
        s=set(l)
        if -ONE in s or any(-i in s for i in s):return -ONE
        s.discard(ONE)
        if not s:return ONE
        if len(s)==1:return next(iter(s))
        key=tuple(sorted(s))
        if key not in self.mem:
            z=self.new();self.mem[key]=z
            for i in key:self.add(-z,i)
            self.add(z,*[-i for i in key])
        return self.mem[key]
    def bound(self,l,k,op):
        k-=l.count(ONE);l=[z for z in l if abs(z)!=ONE]
        if op!='le' and k>len(l) or op!='ge' and k<0:self.add();return
        if not l or op=='ge' and k<=0 or op=='le' and k>=len(l):return
        if k in (0,len(l)):
            for z in l:self.add(z if k else -z)
            return
        c={'ge':CardEnc.atleast,'eq':CardEnc.equals}[op](lits=l,bound=k,top_id=self.n,
                                                         encoding=EncType.seqcounter)
        self.n=max(self.n,c.nv);self.cs.extend(c.clauses)

def ordering(F,E,ords=None):
    n=len(E);V=tuple(range(n));O={}
    for i,j in combinations(V,2):
        z=F.new();O[i,j]=z;O[j,i]=-z
    for i,j,k in combinations(V,3):
        F.add(-O[i,j],-O[j,k],O[i,k]);F.add(O[i,j],O[j,k],-O[i,k])
    if ords is not None:
        trie={}
        for seq in ords:
            node=trie
            for a,b in zip(seq,seq[1:]):node=node.setdefault(O[a,b],{})
        def emit(d):
            if not d:return ONE
            return -F.AND([-F.AND([edge,emit(q)]) for edge,q in d.items()])
        F.add(emit(trie))
    cell={(i,j):F.AND([O[i,j],E[i][j]]) for i in V for j in V if i!=j and E[i][j]!=-ONE}
    prev=cell
    for stage in range(2,6):
        nxt={}
        for (i,j),w in cell.items():
            dest=F.new() if stage<5 else -ONE;nxt[i,j]=dest
            for h in V:
                if h==i or h==j:continue
                q=(h,j) if stage%2==0 else (i,h)
                if q in prev:F.add(-prev[q],-w,-(O[h,i] if stage%2==0 else O[j,h]),dest)
        prev=nxt
    return O
def side_formula(k,J,t):
    R,G,maps,ords=types[k]
    F=Fml();E=[[-ONE]*18 for _ in range(18)]
    def edge(a,b,z):E[a][b]=E[b][a]=z
    for a,b in tp:edge(a,b,-ONE if R[a]>>b&1 else ONE)
    for i in range(6):
        edge(17,11+i,ONE)
        for h in T:edge(h,11+i,11*i+h+1 if t[i] else -ONE)
        F.bound([E[h][11+i] for h in T],t[i],'eq')
    for h,(i,j) in enumerate(P6):edge(11+i,11+j,-ONE if J>>h&1 else ONE)
    for a in T:F.bound([E[a][11+j] for j in range(6)],6-(10-pc(R[a])),'ge')
    for q in combinations(range(18),4):F.add(*(E[a][b] for a,b in combinations(q,2)))
    return F,E
def timed(S,sec):
    alarm=Timer(max(.05,sec),S.interrupt);alarm.start()
    try:return S.solve_limited(expect_interrupt=True)
    finally:alarm.cancel();alarm.join();S.clear_interrupt()
def replay(cs,pr,sec):
    end=monotonic()+sec
    with Solver(name='m22',bootstrap_with=cs) as S:
        ct=0
        for line in (pr or [])+['0']:
            if line.startswith('d'):continue
            if monotonic()>end:return False,ct
            q=list(map(int,line.split()));assert q.pop()==0
            if S.propagate(assumptions=[-x for x in q])[0]:return False,ct
            ct+=1
            if not q:return True,ct
            S.add_clause(q)
def rowmask(X):return mask(11*i+h for i,z in enumerate(X) for h in bits(z))
def bagR(k,J,X):
    R=types[k][0].copy()+[0]*7
    for i,z in enumerate(X):
        R[11+i]=ALL^z
        for h in bits(ALL^z):R[h]|=1<<(11+i)
    for h,(a,b) in enumerate(P6):
        if J>>h&1:R[11+a]|=1<<(11+b);R[11+b]|=1<<(11+a)
    R[17]=ALL
    for h in T:R[h]|=1<<17
    return R
shapes.sort(key=lambda q:(q[0],pc(q[1]),q[1],q[2]))
counts=Counter();rups=0;unknown=[]
for ni,(k,J,t) in enumerate(shapes):
    rem=start+182-monotonic()
    if rem<1:break
    share=max(.12,min(14,rem/(len(shapes)-ni)))
    F,E=side_formula(k,J,t)
    with Solver(name='g4',bootstrap_with=F.cs,with_proof=True) as S:
        ans=timed(S,min(.8,share/3))
        if ans is False:
            ok,c=replay(F.cs,S.get_proof(),min(1.8,share/3));rups+=c
            counts['colour UNSAT checked' if ok else 'colour UNSAT not replayed']+=1
            continue
    O=ordering(F,E,types[k][3])
    end=monotonic()+share
    with Solver(name='g4',bootstrap_with=F.cs) as S:
        while monotonic()<end:
            ans=timed(S,end-monotonic())
            if ans is not True:break
            M=set(S.get_model())
            X=tuple(mask(h for h in T if E[h][11+i] in M) for i in range(6))
            Y=canonical(k,J,X)
            bags[k].add((J,Y))
            R=bagR(k,J,X)
            seq=sorted(range(18),key=lambda v:sum(O[h,v] in M for h in range(18) if h!=v))
            assert ordered(R,seq) and not has_clique(R,(1<<18)-1,4)
            assert min(17-pc(z) for z in R)>=6 and sum(17-pc(z) for z in R)==116
            for Z in orbit(k,J,X):
                for W in {tuple(Z[i] for i in p) for p in jperms(J,t)}:
                    S.add_clause([-1-h for h in bits(rowmask(W))])
        else:ans=None
        if ans is False:counts['ordered enumeration exhausted']+=1
        else:counts['not exhausted']+=1;unknown.append((k,hex(J),t))
print("bag search",dict(counts),"unrun",len(shapes)-sum(counts.values()),"RUP additions",rups,
      "distinct known bags",list(map(len,bags)),"incomplete sample",unknown[:5],
      "seconds",round(monotonic()-start,1),flush=True)

# Glue on the SAME labelled 11-set. The cut is the only free matrix.
# A red K5 not already excluded inside the bags gives a positive cut
# rectangle. A minimal cut has a private rectangle for each blue cell.
# Enumerate all minimal hitting sets of size <=3 by exact branching.
def outside(J,X):
    out=[]
    for n in (1,2,3):
        for q in combinations(range(6),n):
            if not all(J>>P6.index(z)&1 for z in combinations(q,2)):continue
            r=ALL
            for i in q:r &= ~X[i]
            out.append((q,r))
    return out
def rects(k,A,B):
    R=types[k][0];res=set()
    for q,a in A:
        for w,b in B:
            need=5-len(q)-len(w)
            if 0<=need<=2 and has_clique(R,a&b,need):
                res.add(mask(6*i+j for i in q for j in w))
    return sorted(res,key=pc)
def hitsets(rect):
    seen=set();out=set()
    def f(m):
        if m in seen:return
        seen.add(m)
        for h in rect:
            if not m&h:
                if pc(m)<3:
                    for j in bits(h):f(m|1<<j)
                return
        if pc(m) in (2,3) and all(any(h&m==1<<j for h in rect) for j in bits(m)):
            out.add(m)
    f(0);return out
def jointR(k,J,X,K,Y,cut):
    R=[0]*25
    def r(a,b):
        R[a]|=1<<b;R[b]|=1<<a
    for h,(a,b) in enumerate(tp):
        if reps[k]>>h&1:r(a,b)
    for off,jj,zz,other in ((11,J,X,24),(17,K,Y,23)):
        for i,z in enumerate(zz):
            r(off+i,other)
            for a in bits(ALL^z):r(a,off+i)
        for h,(a,b) in enumerate(P6):
            if jj>>h&1:r(off+a,off+b)
    for i in range(6):
        for j in range(6):
            if not cut>>(6*i+j)&1:r(11+i,17+j)
    for a in T:r(a,23);r(a,24)
    r(23,24);return R
def viable(R):
    d=[24-pc(z) for z in R]
    if min(d)<6:return False
    if any(not has_clique(R,R[i]&R[j],3) for i,j in combinations(range(25),2) if not R[i]>>j&1):
        return False
    sums=[sum(d[i] for i in q) for q in combinations(range(25),4)
          if all(R[i]>>j&1 for i,j in combinations(q,2))]
    s=min(sums)
    return s in (27,28) and any(R[i]>>j&1 and d[i]+d[j]+12==s for i,j in tp)
st=Counter();steps=0;examples=[]
for k in range(2):
    bb=sorted(bags[k])
    for a,(J,X) in enumerate(bb):
        if monotonic()-start>276:break
        stab=[m for m in types[k][2] if min(tuple(m[X[i]] for i in p)
                for p in jperms(J,tuple(map(pc,X))))==X]
        left=outside(J,X)
        for K,Y in bb[a:]:
            if monotonic()-start>276:break
            live=set(orbit(k,K,Y))
            ps=jperms(K,tuple(map(pc,Y)))
            while live and monotonic()-start<276:
                W=min(live)
                live.difference_update(min(tuple(m[W[i]] for i in p) for p in ps) for m in stab)
                st['overlays']+=1
                rect=rects(k,left,outside(K,W))
                for cut in hitsets(rect):
                    e=87+pc(cut);st[e,'minimal cuts']+=1
                    R=jointR(k,J,X,K,W,cut)
                    if not viable(R):continue
                    st[e,'globally critical/minimum marks']+=1
                    F=Fml()
                    E=[[-ONE if i==j or R[i]>>j&1 else ONE for j in range(25)] for i in range(25)]
                    O=ordering(F,E)
                    with Solver(name='g4',bootstrap_with=F.cs,with_proof=True) as S:
                        ans=timed(S,min(2,max(.05,start+278-monotonic())))
                        if ans is False:
                            ok,c=replay(F.cs,S.get_proof(),1);steps+=c
                            st[e,'order checked' if ok else 'order UNSAT not replayed']+=1
                        elif ans is None:st[e,'order UNKNOWN']+=1
                        else:
                            M=set(S.get_model())
                            seq=sorted(range(25),key=lambda i:sum(O[j,i] in M for j in range(25) if i!=j))
                            nr=sum(all(R[i]>>j&1 for i,j in combinations(q,2)) for q in combinations(seq,5))
                            na=sum(all(not R[i]>>j&1 for i,j in ((a,f),(b,f),(b,y),(c,y),(c,d)))
                                   for a,b,c,d,y,f in combinations(seq,6))
                            m=mask(h for h,(i,j) in enumerate(combinations(seq,2)) if R[i]>>j&1)
                            assert nr==na==0 and 300-pc(m)==e
                            print("CERTIFIED 25-vertex red lex mask",hex(m),e,nr,na,flush=True)
                            examples.append(hex(m))
print("joint (58,58) T11/29 counts",dict(st),"order RUP additions",steps,
      "gluing deadline reached",monotonic()-start>=276,"certificates",examples,
      "seconds",round(monotonic()-start,1))
```
