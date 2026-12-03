```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Re-root the degree-seven anchor, not the vertex order. If an unordered
# anchor profile has been excluded by a checked proof, it is excluded at
# EVERY all-degree-seven red K4. In particular, replacing any anchor by
# one of its private neighbours gives another red K4. Three of the four
# incidence bits are still fixed, so the exact profile test reduces to
# counting blue neighbours in eight disjoint, explicitly known classes.
V=range(25)
E=list(combinations(V,2))
P=range(4)
per=list(permutations(P))
ren=[[sum(1<<p[i] for i in P if b>>i&1) for b in range(16)] for p in per]
profiles=[]
for m in (5,6,7):
    for W in combinations_with_replacement([s for s in range(16) if s.bit_count()>=2],m):
        p=tuple(7-sum(s>>i&1 for s in W) for i in P)
        if min(p)<2 or max(p)>4 or sum(p)+m!=21:continue
        if W==min(tuple(sorted(tr[b] for b in W)) for tr in ren):profiles.append((W,p))
assert len(profiles)==18
def signatures(live):
    out=set()
    for ix in live:
        w,p=profiles[ix]
        masks=list(w)+[1<<i for i in P for _ in range(p[i])]
        for tr in ren:
            c=Counter(tr[s] for s in masks)
            out.add(tuple(c[i] for i in range(16)))
    return sorted(out)

class CNF:
    def __init__(self):
        self.n=1;self.cs=[[1]];self.oc={};self.dc={}
    def new(self):
        self.n+=1;return self.n
    def add(self,*ls):
        a=set(ls)-{-1}
        if 1 in a or any(-i in a for i in a):return
        self.cs.append(sorted(a,key=abs))
    def OR(self,*ls):
        a=set(ls)-{-1}
        if 1 in a or any(-i in a for i in a):return 1
        if not a:return -1
        if len(a)==1:return next(iter(a))
        key=tuple(sorted(a))
        if key not in self.oc:
            v=self.oc[key]=self.new()
            self.cs.append([-v,*key]);self.cs.extend([v,-i] for i in key)
        return self.oc[key]
    def AND(self,*ls):return -self.OR(*(-v for v in ls))
    def ge(self,ls,k):
        ls=tuple(sorted(ls));k-=ls.count(1);ls=tuple(v for v in ls if abs(v)>1)
        if k<=0:return 1
        if k>len(ls):return -1
        if k==1:return self.OR(*ls)
        if k==len(ls):return self.AND(*ls)
        key=(ls,k)
        if key not in self.dc:
            self.dc[key]=self.OR(self.ge(ls[:-1],k),self.AND(ls[-1],self.ge(ls[:-1],k-1)))
        return self.dc[key]
    def equal(self,ls,k):return self.AND(self.ge(ls,k),-self.ge(ls,k+1))
    def cap(self,ls,k,g=1):
        ls=list(ls);k-=ls.count(1);a=[v for v in ls if abs(v)>1]
        if g==-1 or k>=len(a):return
        if k<0:self.add(-g);return
        if not k:
            for v in a:self.add(-g,-v)
            return
        f=CardEnc.atmost(a,k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,f.nv)
        self.cs.extend(c if g==1 else [-g,*c] for c in f.clauses)
    def x(self,i,j):return self.X[min(i,j),max(i,j)]
    def clique(self,k,col):
        def rec(q,can):
            if len(q)==k:
                self.add(*(col*self.X[p] for p in combinations(q,2)));return
            for t,a in enumerate(can):
                if len(q)+len(can)-t<k:break
                rec(q+(a,),[b for b in can[t+1:] if col*self.x(a,b)!=1])
        rec((),list(V))

def make(ix,e,live):
    W,p=profiles[ix];D=2*e-175
    ty=[0]*4+[1<<i for i in P for _ in range(p[i])]+list(W)
    F=CNF();X=F.X={};x=F.x
    for i,j in E:
        if i<4:X[i,j]=1 if ty[j]>>i&1 else -1
        elif ty[i]==ty[j] and ty[i].bit_count()==1:X[i,j]=1
        else:X[i,j]=F.new()
    flags=[]
    for i in V:
        if i<4:flags.append([]);continue
        row=[x(i,j) for j in V if i!=j]
        F.cap([-v for v in row],17);F.cap(row,7+D)
        f=[F.ge(row,7+k) for k in range(1,D+1)]
        flags.append(f)
    hi=[f[0] if f else -1 for f in flags]
    fs=sum(flags,[]);F.cap(fs,D);F.cap([-v for v in fs],len(fs)-D)
    for i,j in E:
        g=x(i,j)
        if g==1:continue
        common=[F.AND(x(i,k),x(j,k)) for k in V if k not in (i,j)]
        pen=[-v for v in flags[i]+flags[j]]
        F.cap(common+pen,2+len(pen),-g)
    S=signatures(live)
    # Exact profile for the replacement K4, including every connector.
    for i in P:
        other=[j for j in P if j!=i]
        for u in range(4,25):
            if ty[u]!=(1<<i):continue
            groups=defaultdict(list)
            for k in V:
                if k==u or k in other:continue
                m=sum(1<<j for j in other if x(k,j)==1)
                groups[m].append(x(k,u))
            choices=set()
            for s in S:
                if any(s[m]+s[m|(1<<i)]!=len(groups[m])
                       for m in range(16) if not m>>i&1):continue
                choices.add(tuple(s[m|(1<<i)] for m in sorted(groups)))
            opts=[F.AND(*(F.equal(g,h) for g,h in zip(
                    (groups[m] for m in sorted(groups)),a))) for a in choices]
            F.add(hi[u],*opts)
    # Any red triangle consisting of anchors i,j and a low vertex u
    # must have a permitted three-bit projection as soon as it has a
    # low red extension. The fourth vertex itself contributes one 000.
    triples=set()
    for s in S:
        triples.add(tuple(s[m]+s[m|8]+(m==0) for m in range(8)))
    for i,j in combinations(P,2):
        T=[k for k in V if k not in (i,j) and x(i,k)==x(j,k)==-1]
        L=[x(a,b) for a,b in combinations(T,2)]
        F.add(F.ge(L,{9:16,10:20,11:29}[len(T)]))
        F.cap(L,4*len(T)-10)
        for u in T:
            F.add(F.ge([x(u,v) for v in T if v!=u],len(T)-6))
            groups=[[] for _ in range(4)]
            for k in V:
                if k not in (i,j,u):
                    m=(x(i,k)==1)+2*(x(j,k)==1)
                    groups[m].append(x(k,u))
            opts=[]
            for s in triples:
                if all(len(groups[m])==s[m]+s[m|4] for m in range(4)):
                    opts.append(F.AND(*(F.equal(groups[m],s[m|4]) for m in range(4))))
            good=F.OR(*opts)
            for v in T:
                if u!=v:F.add(hi[u],hi[v],x(u,v),good)
    # The common red neighbours of any red triple form a blue clique.
    # Encode this bound up front when a vertex is an anchor.
    for i in P:
        T=[a for a in V if a!=i and x(i,a)==-1]
        for a,b in combinations(T,2):
            if x(a,b)!=1:
                F.cap([F.AND(-x(a,k),-x(b,k)) for k in T if k not in (a,b)],5,-x(a,b))
    F.clique(5,1);F.clique(6,-1)
    for i in range(4,24):
        j=i+1
        if ty[i]!=ty[j]:continue
        eq=1
        for k in V:
            if k in (i,j):continue
            a,b=x(i,k),x(j,k)
            if a==b:continue
            F.add(-eq,-a,b)
            eq=F.AND(eq,-F.AND(a,-b),-F.AND(-a,b))
    return F,hi,S

def recheck(cs,pr,deadline):
    with Solver(name='m22',bootstrap_with=cs) as ck:
        count=0
        for line in list(pr or [])+['0']:
            if line.startswith('d'):continue
            if count%512==0 and monotonic()>deadline:return None
            c=list(map(int,line.split()));assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-v for v in c])
            if ok:return None
            count+=1
            if not c:return count
            ck.add_clause(c)

def lazy(F,B,hi,sigs):
    out=[]
    def add(ls):
        a=set(ls)-{-1};assert 1 not in a;out.append(list(a))
    for a,b,c in combinations(V,3):
        q=(a,b,c)
        if any(B[i]>>j&1 for i,j in combinations(q,2)):continue
        t=[k for k in V if k not in q and not (B[a]|B[b]|B[c])>>k&1]
        if len(t)>5:
            add([*(F.X[p] for p in combinations(q,2)),*(F.x(i,k) for k in t[:6] for i in q)])
    allowed=set(sigs)
    low=[i for i in V if B[i].bit_count()==7]
    for q in combinations(low,4):
        if any(B[i]>>j&1 for i,j in combinations(q,2)):continue
        ty={k:sum(1<<s for s,i in enumerate(q) if B[i]>>k&1) for k in V if k not in q}
        c=Counter(ty.values())
        if tuple(c[i] for i in range(16)) in allowed:continue
        # A certificate of an impossible rooted distribution: fixed
        # incidences of a subset of the outsiders suffice if no remaining
        # signature dominates their counts.
        selected=list(ty)
        for k in list(selected):
            c[ty[k]]-=1
            if any(all(m[h]>=v for h,v in c.items()) for m in sigs):c[ty[k]]+=1
            else:selected.remove(k)
        add([*(hi[i] for i in q),*(F.X[p] for p in combinations(q,2)),
             *( -F.x(i,k) if B[i]>>k&1 else F.x(i,k) for i in q for k in selected)])
    return out

start=monotonic();end=start+272
for e,live0,stop in [(90,[3,4,6,7,9,14,15,16,17],start+184),
                     (89,[3],end),(88,[],end)]:
    live=set(live0)
    for ix in live0:
        if monotonic()>=stop:break
        F,hi,S=make(ix,e,live)
        deadline=min(stop,monotonic()+max(0,stop-monotonic())/
                     (len(live0)-live0.index(ix)))
        status='UNKNOWN';cuts=0;steps=0
        while monotonic()<deadline:
            with Solver(name='g4',bootstrap_with=F.cs,with_proof=True) as s:
                ans=None
                while ans is None and monotonic()<deadline:
                    s.conf_budget(3500);ans=s.solve_limited()
                if ans is None:break
                if not ans:
                    steps=recheck(F.cs,s.get_proof(),end)
                    if steps:status='RUP checked';live.remove(ix)
                    else:status='UNSAT unchecked'
                    break
                m=set(s.get_model())
                B=[sum(1<<j for j in V if j!=i and F.x(i,j) in m) for i in V]
                assert min(map(int.bit_count,B))==7 and sum(map(int.bit_count,B))==2*e
            more=lazy(F,B,hi,S)
            if not more:
                print("unordered candidate (blue adjacency only)",e,ix,[hex(v) for v in B],flush=True)
                status='unordered model';break
            F.cs.extend(more);cuts+=len(more)
        print(e,ix,status,"RUP",steps,"cuts",cuts,flush=True)
    print("budget",e,"remaining degree-seven profiles",sorted(live),flush=True)
```
