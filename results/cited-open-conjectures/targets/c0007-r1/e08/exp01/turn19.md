```python
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# At budget 88, turn 16 forces a triangle-free red 12-set T inside
# A=N_red(v) of a degree-six root v. Keep BOTH remaining six-sets:
# Z=A\T and C=N_blue(v). Independently give Z and C canonical labels.
# For a red pair in Z its common red neighbours in A are blue-complete:
# its two T-star sizes must sum to at least 7 + its common red count
# inside Z. For a red triangle in Z the stars must cover all of T.
# This enumerates the feasible local budgets before launching SAT.

cpp=r'''
#include <cstdio>
using U=unsigned;
U red[12];
int pc(U x){return __builtin_popcount(x);}
int id(U x){return __builtin_ctz(x);}
U low(int k){return (1u<<k)-1;}
void dfs(int j,U m,U z,int E){
    if(!j){
        if(E>=36)for(int i=0;i<12;i++)printf("%x%c",red[i],i==11?'\n':' ');
        return;
    }
    U rows=low(j),Z=z&rows;
    if(pc(Z)>1||(Z&&j-id(Z)>5))return;
    if(E+j+(j<10?j:10)-1+pc(rows&2046u&~m)+pc(rows&1020u&~z)<36)return;
    U may=0;for(int i=0;i<j;i++)if(!(red[i]&red[j])&&pc(red[i])<5)may|=1u<<i;
    if(Z&~may)return;
    U free=may&~Z;int room=5-pc(red[j])-pc(Z);
    if(room<0)return;
    for(U sub=free;;sub=(sub-1)&free){
        if(pc(sub)<=room){
            U R=Z|sub,S=rows&~R,o=S&m,save=red[j];
            red[j]|=R;for(U x=R;x;x&=x-1)red[id(x)]|=1u<<j;
            dfs(j-1,m|(S&(S-1)),z|(o?S&~low(id(o)+1):0),E+pc(S));
            for(U x=R;x;x&=x-1)red[id(x)]^=1u<<j;red[j]=save;
        }
        if(!sub)break;
    }
}
int main(){dfs(11,0,0,0);}
'''
start=monotonic()
with TemporaryDirectory() as d:
    p=Path(d)/'q.cpp';ex=Path(d)/'q';p.write_text(cpp)
    subprocess.run(['c++','-O3',str(p),'-o',str(ex)],check=True)
    graphs=[tuple(int(s,16) for s in l.split()) for l in
            subprocess.check_output([str(ex)],text=True).splitlines()]

V=range(25);T=range(12);Z=range(12,18);v=18;C=range(19,25);U=range(12,25)
E=list(combinations(V,2));TE=list(combinations(T,2));P=list(combinations(range(6),2))
def bits(s):
    while s:
        b=s&-s;s-=b;yield b.bit_length()-1
def trans(s,pi):return sum(1<<pi[i] for i in bits(s))
rank={p:1<<i for i,p in enumerate(TE)}
uni=(1<<4096)-1
cont={1<<i:sum(1<<b for b in range(4096) if b>>i&1) for i in T}
cont.update({1<<i|1<<j:cont[1<<i]&cont[1<<j] for i,j in TE})
patterns=[]
for gap in range(13):
    order=list(T);order.insert(gap,12);by={}
    for a,b,c,d,e,f in combinations(order,6):
        if 12 not in (a,b,c,d,e,f):continue
        star=internal=0
        for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)):
            if 12 in (i,j):star|=1<<min(i,j)
            else:internal|=rank[tuple(sorted((i,j)))]
        by.setdefault(star,set()).add(internal)
    patterns.append(by)
types=[]
for r in graphs:
    g=nx.Graph();g.add_nodes_from(T);g.add_edges_from(p for p in TE if r[p[0]]>>p[1]&1)
    for t in types:
        gm=nx.algorithms.isomorphism.GraphMatcher(g,t['g'])
        if gm.is_isomorphic():pi=gm.mapping;break
    else:
        t={'g':g,'r':r,'allow':set(),'aut':list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())}
        types.append(t);pi=dict(enumerate(T))
    R=sum(b for p,b in rank.items() if r[p[0]]>>p[1]&1)
    ok=0
    for by in patterns:
        a=uni
        for s,hs in by.items():
            if any(not (R&h) for h in hs):a&=~cont[s]
        ok|=a
    t['allow'].update(trans(b,pi) for b in bits(ok))
for t in types:
    t['allow']={trans(s,p) for s in t['allow'] for p in t['aut']}
    t['bad']=[s for s in range(4096) if s not in t['allow'] and
              all((s^(1<<i)) in t['allow'] for i in bits(s))]
assert len(graphs)==301 and len(types)==5

small=[]
for g in nx.graph_atlas_g():
    if len(g)!=6:continue
    r=[sum(1<<k for k in g[i]) for i in range(6)]
    blue=sum(1<<i for i,(a,b) in enumerate(P) if not(r[a]>>b&1))
    aut=[tuple(pi[i] for i in range(6)) for pi in
         nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    cl=[0]*64;ec=[0]*64;cr=[63]*64
    for s in range(1,64):
        h=s&-s;i=h.bit_length()-1;u=s^h
        ec[s]=ec[u]+(u&~r[i]).bit_count()
        cl[s]=max(cl[u],1+cl[u&r[i]])
        cr[s]=cr[u]&r[i]
    small.append((r,blue,aut,cl,ec,cr))
assert len(small)==156

def catalogue(eA,eT,side):
    core=12 if side=='Z' else 18
    base=eT if side=='Z' else eA
    total=eA if side=='Z' else 82 # remove six blue root edges
    out=[]
    for r,blue,aut,cl,ec,cr in small:
        if cl[-1]>=(4 if side=='Z' else 5):continue
        if any(ec[s]==s.bit_count()*(s.bit_count()-1)//2 and
               s.bit_count()>=(6 if side=='Z' else 5) for s in range(1,64)):continue
        target=total-base-ec[-1]
        lower=[];upper=[]
        for i in range(6):
            di=5-r[i].bit_count()
            lower.append(max(0,(5 if side=='Z' else 5)-di))
            upper.append(4*(core+1)-10-base)
        if not sum(lower)<=target<=sum(upper):continue
        lim=[0]*64;need=[0]*64
        for s in range(1,64):
            sz=s.bit_count()
            lim[s]=4*(core+sz)-10-base-ec[s]
            if side=='C':lim[s]+=min(0,4-sz)
            # Common red neighbours in the satellite set also use slots
            # in the same forbidden-clique bound as those in the core.
            if cl[s]==sz:
                k=(4 if side=='Z' else 5)-sz
                maxn={1:0,2:5,3:12,4:18}[k]
                need[s]=max(0,core+cr[s].bit_count()-maxn)
        sums=[0]*64
        def rec(vals,sm):
            i=len(vals)
            if i==6:
                q=tuple(vals)
                if q==min(tuple(q[j] for j in p) for p in aut):out.append((blue,q))
                return
            for z in range(max(lower[i],target-sm-sum(upper[i+1:])),
                           min(upper[i],target-sm-sum(lower[i+1:]))+1):
                good=True
                for a in range(1<<i):
                    b=a|1<<i;sums[b]=sums[a]+z
                    if not need[b]<=sums[b]<=lim[b]:good=False;break
                if good:rec(vals+[z],sm+z)
        rec([],0)
    return out

Ztab={(a,t):catalogue(a,t,'Z') for a in (58,59) for t in (37,38)}
Ctab={a:catalogue(a,0,'C') for a in (58,59)}
print("canonical six-vertex profile counts at 88: Z by (eA,eT)",
      {k:len(z) for k,z in Ztab.items()},"C by eA",{k:len(z) for k,z in Ctab.items()},flush=True)

class Form:
    def __init__(self):self.n=1;self.cs=[[1]];self.oc={};self.dc={}
    def new(self):self.n+=1;return self.n
    def add(self,*l):
        s=set(l)-{-1}
        if 1 in s or any(-i in s for i in s):return
        self.cs.append(sorted(s,key=abs))
    def OR(self,*ls):
        a=set(ls)-{-1}
        if 1 in a or any(-i in a for i in a):return 1
        if not a:return -1
        if len(a)==1:return next(iter(a))
        key=tuple(sorted(a))
        if key not in self.oc:
            h=self.oc[key]=self.new();self.cs.append([-h,*key]);self.cs.extend([h,-i] for i in key)
        return self.oc[key]
    def AND(self,*ls):return -self.OR(*(-a for a in ls))
    def ge(self,ls,k):
        ls=tuple(sorted(ls));k-=ls.count(1);ls=tuple(v for v in ls if abs(v)>1)
        if k<=0:return 1
        if k>len(ls):return -1
        if k==1:return self.OR(*ls)
        if k==len(ls):return self.AND(*ls)
        key=ls,k
        if key not in self.dc:self.dc[key]=self.OR(self.ge(ls[:-1],k),self.AND(ls[-1],self.ge(ls[:-1],k-1)))
        return self.dc[key]
    def cap(self,ls,k,g=1):
        a=list(ls);k-=a.count(1);a=[v for v in a if abs(v)>1]
        if g==-1 or k>=len(a):return
        if k<0:self.add(-g);return
        if not k:
            for v in a:self.add(-g,-v)
            return
        z=CardEnc.atmost(a,k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,z.nv);self.cs.extend(c if g==1 else [-g,*c] for c in z.clauses)
    def x(self,i,j):return self.X[min(i,j),max(i,j)]

def make(t,eA):
    f=Form();r=t['r'];eT=66-t['g'].number_of_edges();x=f.x
    f.X={}
    for i,j in E:
        if j<12:f.X[i,j]=-1 if r[i]>>j&1 else 1
        elif v in (i,j):f.X[i,j]=1 if j in C else -1
        else:f.X[i,j]=f.new()
    def root(S,G,opts):
        selectors=[]
        stars=[[x(i,k) for k in G] for i in S]
        internal=[x(i,j) for i,j in combinations(S,2)]
        for m,q in opts:
            h=f.new();selectors.append(h)
            for k,g in enumerate(internal):f.add(-h,g if m>>k&1 else -g)
            for L,z in zip(stars,q):
                f.add(-h,f.ge(L,z));f.add(-h,-f.ge(L,z+1))
        f.add(*selectors)
    root(Z,T,Ztab[eA,eT]);root(C,range(18),Ctab[eA])
    # Choose T to be witnessed by either an A5 row or a tight red
    # pair in C. The latter has six incidences to A in total when
    # mode 1 of turn 16 first fails, with disjoint supports.
    zero={i:f.AND(*(-x(i,k) for k in T)) for i in U}
    gates=[f.AND(zero[i],*(x(i,k) for k in Z if k!=i)) for i in Z]
    for i,j in combinations(C,2):
        gates.append(f.AND(-x(i,j),zero[i],zero[j],
                           *(f.OR(x(i,k),x(j,k)) for k in Z),
                           *(-f.AND(x(i,k),x(j,k)) for k in Z)))
    f.add(*gates)
    for i in U:
        for h in t['bad']:f.add(*(-x(i,k) for k in bits(h)))
    for i in V:f.add(f.ge([x(i,k) for k in V if k!=i],6))
    for a,b in TE:
        if not r[a]>>b&1:continue
        # The complement of T has no triangle-free red 12-set at 88
        # (turns 8, 9 and 13). Hence every red edge of T sees at least
        # two different outsiders. Its common red outsiders are
        # triangle-free, so have max red degree five and AP6 capacity.
        seen={k:f.OR(x(a,k),x(b,k)) for k in U}
        f.add(f.ge(list(seen.values()),2))
        for k in U:
            f.cap([f.AND(-seen[j],-x(k,j)) for j in U if j!=k],5,-seen[k])
    f.cap([x(i,j) for i,j in combinations(U,2)],42)
    # Every red triangle in U sees a vertex cover of the red graph T.
    # This encodes the K5 constraint with at most thirteen shared star
    # indicators per triangle. All blue 6-cliques are forbidden as well.
    def forbid(k,sign,vertices):
        def rec(q,can):
            if len(q)==k:
                f.add(*(sign*x(i,j) for i,j in combinations(q,2)));return
            for z,i in enumerate(can):
                if len(q)+len(can)-z<k:break
                rec(q+(i,),[j for j in can[z+1:] if sign*x(i,j)!=1])
        rec((),list(vertices))
    forbid(5,1,V);forbid(6,-1,V)
    for q in combinations(U,3):
        h=f.AND(*(-x(i,j) for i,j in combinations(q,2)))
        if h==-1:continue
        sees=[f.OR(*(x(k,i) for i in q)) for k in T]
        f.add(-h,f.ge(sees,7))
        for a,b in TE:
            if r[a]>>b&1:f.add(-h,sees[a],sees[b])
    for i,j in combinations(U,2):
        f.cap([f.AND(-x(i,k),-x(j,k)) for k in V if k not in (i,j)],12,-x(i,j))
    # No disjoint triangle-free 12-set: each of the 13 deletions of
    # the outside induces a red triangle. These are positive witnesses.
    redtri={q:f.AND(*(-x(i,j) for i,j in combinations(q,2))) for q in combinations(U,3)}
    for k in U:f.add(*(h for q,h in redtri.items() if k not in q))
    # Only use twin transpositions in T: Z,C are already canonical.
    for a in T:
        for b in range(a+1,12):
            if r[a]!=r[b]:continue
            eq=1
            for k in U:
                l,h=x(a,k),x(b,k)
                if l==h:continue
                f.add(-eq,-l,h)
                eq=f.AND(eq,-f.AND(l,-h),-f.AND(-l,h))
            break
    return f

def rup(cs,proof,end):
    with Solver(name='m22',bootstrap_with=cs) as ck:
        steps=0
        for l in list(proof or [])+['0']:
            if l.startswith('d'):continue
            if steps%512==0 and monotonic()>end:return None
            c=list(map(int,l.split()));assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-i for i in c])
            if ok:return None
            steps+=1
            if not c:return steps
            ck.add_clause(c)

stop=start+278
jobs=[(a,k) for a in (59,58) for k in range(5)]
resolved=[];unresolved=[]
for job,(eA,k) in enumerate(jobs):
    t=types[k];eT=66-t['g'].number_of_edges()
    if not Ctab[eA] or not Ztab[eA,eT]:
        resolved.append((eA,k,'empty catalogue'));continue
    f=make(t,eA)
    end=monotonic()+max(0,stop-monotonic())/(len(jobs)-job)
    with Solver(name='g4',bootstrap_with=f.cs,with_proof=True) as s:
        ans=None
        while ans is None and monotonic()<end:
            s.conf_budget(1800);ans=s.solve_limited()
        if ans is False:
            steps=rup(f.cs,s.get_proof(),stop+4)
            if steps:resolved.append((eA,k,steps))
            else:unresolved.append((eA,k,'unchecked UNSAT'))
        elif ans is True:
            pos=set(s.get_model())
            B={p for p,h in f.X.items() if h in pos}
            assert len(B)==88 and not any(all(p not in B for p in combinations(q,2))
                                         for q in combinations(V,5))
            ap=sum(all(p in B for p in ((a,h),(b,h),(b,g),(c,g),(c,d)))
                   for a,b,c,d,g,h in combinations(V,6))
            mask=hex(sum(1<<i for i,p in enumerate(E) if p not in B))
            print("model in its present order: eA, T type, red mask, blue AP6 count",
                  eA,k,mask,ap,flush=True)
            if ap==0:
                print("DIRECT WITNESS: 0/53130 red K5 and 0/177100 blue AP6",flush=True)
                break
            unresolved.append((eA,k,'unordered model'))
        else:unresolved.append((eA,k,'UNKNOWN'))
    print("88 delta=6 e(A)",eA,"T type",k,"checked",
          resolved[-1:] if resolved and resolved[-1][:2]==(eA,k) else [],
          "unresolved",unresolved[-1:] if unresolved and unresolved[-1][:2]==(eA,k) else [],
          flush=True)
print("budget 88 degree-six summary: checked",resolved,"unresolved",unresolved,flush=True)
```
