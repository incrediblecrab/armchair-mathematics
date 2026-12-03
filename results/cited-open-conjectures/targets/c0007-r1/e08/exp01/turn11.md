```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Check the degree-seven branches with proof logging. If two opposite
# anchors have 12 common red neighbours T, every red edge of T must
# collectively see at least two vertices outside T in blue: otherwise
# deleting at most one outside vertex gives the disjoint 12-set already
# excluded by the checked rectangle enumeration. Use this on all fixed
# 12-sets, not just on the two opposite anchor pairs.
V=range(25)
edges=list(combinations(V,2))
pairs=list(combinations(range(4),2))
ren=[[sum(1<<p[i] for i in range(4) if b>>i&1) for b in range(16)]
     for p in permutations(range(4))]
profiles=[]
for m in (5,6,7):
    for W in combinations_with_replacement([s for s in range(16) if s.bit_count()>=2],m):
        p=tuple(7-sum(s>>i&1 for s in W) for i in range(4))
        if min(p)<2 or max(p)>4 or sum(p)+m!=21:continue
        if W==min(tuple(sorted(tr[b] for b in W)) for tr in ren):profiles.append((W,p))
assert len(profiles)==18

class CNF:
    def __init__(self):
        self.n=1;self.c=[[1]];self.cache={}
    def var(self):self.n+=1;return self.n
    def add(self,*l):
        s=set(l)
        if 1 in s or any(-i in s for i in s):return
        s.discard(-1);self.c.append(sorted(s,key=abs))
    def cap(self,ls,k,g=1):
        if g==-1:return
        a=[l for l in ls if abs(l)!=1];k-=ls.count(1)
        if k<0:self.add(-g);return
        if k>=len(a):return
        if not k:
            for v in a:self.add(-g,-v)
            return
        f=CardEnc.atmost(a,k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,f.nv)
        self.c.extend(c if g==1 else [-g,*c] for c in f.clauses)
    def atleast(self,ls,k,g=1):self.cap([-v for v in ls],len(ls)-k,g)
    def both(self,a,b):
        if a==-1 or b==-1 or a==-b:return -1
        if a==1 or a==b:return b
        if b==1:return a
        key=tuple(sorted((a,b)))
        if key not in self.cache:
            v=self.cache[key]=self.var()
            self.c.extend([[-v,a],[-v,b],[v,-a,-b]])
        return self.cache[key]

def make(W,p,e):
    F=CNF();D=2*e-175
    types=[0]*4+[1<<i for i in range(4) for _ in range(p[i])]+list(W)
    x={}
    for i,j in edges:
        if i<4:x[i,j]=1 if types[j]>>i&1 else -1
        elif types[i]==types[j] and types[i].bit_count()==1:x[i,j]=1
        else:x[i,j]=F.var()
    def edge(i,j):return x[min(i,j),max(i,j)]
    inc=[[edge(i,j) for j in V if i!=j] for i in V]
    flags=[[] for i in V]
    for i in range(4,25):
        row=inc[i]
        F.atleast(row,7);F.cap(row,7+D)
        for k in range(1,D+1):
            h=F.var();flags[i].append(h)
            F.cap(row,7+k-1,-h);F.atleast(row,7+k,h)
    fs=sum(flags,[])
    F.cap(fs,D);F.atleast(fs,D)
    # Codegree bound on every red pair, expressed as blue-intersection
    # size <= (maxcommon-9) + degree excess of its two endpoints.
    for i,j in edges:
        g=x[i,j]
        if g==1:continue
        common=[F.both(edge(i,k),edge(j,k)) for k in V if k!=i and k!=j]
        pen=[-h for h in flags[i]+flags[j]]
        F.cap(common+pen,(2 if e==88 else 3)+len(pen),-g)
    for i,j in pairs:
        T=[k for k in V if k not in (i,j) and edge(i,k)==edge(j,k)==-1]
        n=len(T)
        assert 9<=n<=12
        z=[edge(a,b) for a,b in combinations(T,2)]
        F.atleast(z,{9:16,10:20,11:29,12:37}[n]);F.cap(z,4*n-10)
        for a in T:
            F.atleast([edge(a,b) for b in T if b!=a],n-6)
        if n==12:
            U=set(V)-set(T)
            for a,b in combinations(T,2):
                g=edge(a,b)
                if g==1:continue
                union=[-F.both(-edge(a,k),-edge(b,k)) for k in sorted(U)]
                F.atleast(union,2,-g)
    # For every red triple including an anchor its common red set is
    # blue-complete, hence size at most five in EVERY vertex order.
    for i in range(4):
        T=[k for k in V if k!=i and edge(i,k)==-1]
        assert len(T)==17
        for a,b in combinations(T,2):
            if a<4 or b<4 or edge(a,b)==1:continue
            F.cap([F.both(-edge(a,h),-edge(b,h)) for h in T if h not in (a,b)],
                  5,-edge(a,b))
    def reds(q,can):
        if len(q)==5:
            F.add(*(x[a,b] for a,b in combinations(q,2)));return
        for t,a in enumerate(can):
            if len(q)+len(can)-t<5:break
            reds((*q,a),[b for b in can[t+1:] if x[a,b]!=1])
    reds((),list(V))
    for i in range(4,24):
        j=i+1
        if types[i]!=types[j]:continue
        eq=1
        for k in V:
            if k in (i,j):continue
            a,b=edge(i,k),edge(j,k)
            if a==b:continue
            F.add(-eq,-a,b)
            if a==-b:break
            h=F.var();F.add(-eq,-a,-b,h);F.add(-eq,a,b,h)
            eq=h
    return F,x

def check_rup(clauses,proof,deadline):
    # Deletions can be ignored in a RUP check. The checker uses only
    # assumption propagation, never solve(), and admits only RUP lines.
    steps=0;empty=False
    with Solver(name='m22',bootstrap_with=clauses) as ck:
        for line in proof:
            if line.startswith('d'):continue
            if steps%1000==0 and monotonic()>deadline:return None,steps
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-l for l in c])
            if ok:return False,steps
            ck.add_clause(c);steps+=1
            if not c:empty=True;break
    return empty,steps

def candidate_cuts(B,x,e):
    # Every literal of each cut is false in this particular candidate.
    cuts=[]
    def edge(i,j):return x[min(i,j),max(i,j)]
    def cut(ls):
        a=set(ls)-{-1}
        assert 1 not in a
        cuts.append(sorted(a,key=abs))
    for i,j in edges:
        if B[i]>>j&1:continue
        T=[k for k in V if k not in (i,j) and not ((B[i]|B[j])>>k&1)]
        for a in T:
            R=[k for k in T if k!=a and not B[a]>>k&1]
            if len(R)>5:
                cut([edge(i,j),edge(i,a),edge(j,a),
                     *(edge(v,k) for k in R[:6] for v in (i,j,a))])
        if len(T)==12:
            U=set(V)-set(T)
            for a,b in combinations(T,2):
                if B[a]>>b&1:continue
                common=[k for k in U if not (B[a]|B[b])>>k&1]
                if len(common)>=12:
                    cut([edge(i,j),*(edge(v,k) for k in T for v in (i,j)),
                         edge(a,b),*(edge(v,k) for k in common[:12] for v in (a,b))])
    def clique(q,can):
        if len(q)==6:
            cut([-x[a,b] for a,b in combinations(q,2)]);return
        while can.bit_count()+len(q)>=6:
            z=can&-can;can-=z;i=z.bit_length()-1
            clique((*q,i),can&B[i])
    clique((),(1<<25)-1)
    return cuts

global_end=monotonic()+274
for e,secs in ((90,47),(89,73),(88,140)):
    begin=monotonic()
    stop=min(global_end,begin+secs)
    immediate=[];checked=[];unknown=[];models=[]
    stats=Counter()
    for ix,(W,p) in enumerate(profiles):
        t={ij:sum(all(b>>i&1 for i in ij) for b in W) for ij in pairs}
        if (max(t.values())>(2 if e==88 else 3) or
            any(t[i,j]==t[tuple(k for k in range(4) if k not in (i,j))]==3 for i,j in pairs)):
            immediate.append(ix);continue
        if monotonic()>=stop:unknown.append(ix);continue
        F,x=make(W,p,e)
        end=min(stop,monotonic()+({90:3.0,89:6.5,88:14.0}[e]))
        # Restart proof logging after a lazy cut. Only the final run is
        # used as proof, with all justified cuts present from the start.
        done=False
        while not done and monotonic()<end:
            with Solver(name='g4',bootstrap_with=F.c,with_proof=True) as s:
                ans=None
                while ans is None and monotonic()<end:
                    s.conf_budget(1800);ans=s.solve_limited()
                if ans is None:break
                if ans is False:
                    proof=s.get_proof() or []
                    if not proof or proof[-1].strip()!='0':proof.append('0')
                    result,steps=check_rup(F.c,proof,min(stop,global_end))
                    stats['RUP additions']+=steps
                    if result:
                        checked.append(ix);done=True
                    else:
                        print("RUP check not completed",e,ix,result,steps,flush=True)
                    break
                pos=set(s.get_model())
                B=[sum(1<<j for j in V if j!=i and x[min(i,j),max(i,j)] in pos) for i in V]
                assert min(v.bit_count() for v in B)==7 and sum(v.bit_count() for v in B)==2*e
            cuts=candidate_cuts(B,x,e)
            if not cuts:
                models.append(ix);done=True
            else:
                F.c.extend(cuts);stats['valid lazy cuts']+=len(cuts)
        if not done:unknown.append(ix)
    assert sorted(immediate+checked+unknown+models)==list(range(18))
    print("budget",e,"delta=7: immediate",immediate,"RUP checked",checked,
          "unknown",unknown,"unordered models only",models,dict(stats),
          "seconds",round(monotonic()-begin,1),flush=True)
```
