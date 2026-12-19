```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import ctypes as ct
import networkx as nx
import os, shutil, subprocess, tempfile, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# First close the missing-parent dependency at outer degree 6. Then exploit
# the symmetry of the two saturated roots at outer and inner degree 7:
# their closed neighborhoods are disjoint, leaving the SAME seven-vertex
# set B for both inner searches.
start=time.monotonic()
src=r'''
#include <algorithm>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using G=vector<int>;using K=unsigned long long;
int pc(int s){return __builtin_popcount((unsigned)s);}
int ix(int s){return __builtin_ctz((unsigned)s);}
G grow(G a,int s){int n=a.size();a.push_back(s);for(;s;s&=s-1)a[ix(s)]|=1<<n;return a;}
G comps(const G&a,int s){G v;while(s){int u=s&-s,c=0;while(u){int b=u&-u;u-=b;c|=b;u|=a[ix(b)]&s&~c;}v.push_back(c);s&=~c;}return v;}
vector<char> rows(const G&a,bool pendant){
 int n=a.size(),F=(1<<n)-1;vector<char>ok(F+1,1);
 for(int z=1;z<=F;++z){int k=pc(z);if(k!=5&&!(pendant&&k==4))continue;
 int ds=0;bool valid=true;for(int t=z;t;t&=t-1){int d=pc(a[ix(t)]&z);if(d>2){valid=false;break;}ds+=d;}
 if(!valid||(k==4?ds!=6:(ds!=6&&ds!=8)))continue;
 G cs=comps(a,z);if(cs.size()>(k==4?1u:2u))continue;int ends[2]={};
 for(int i=0;i<(int)cs.size();++i)for(int s=cs[i];s;s&=s-1)if(pc(a[ix(s)]&cs[i])<=1)ends[i]|=s&-s;
 auto reject=[&](int pat){int free=F^z,s=free;for(;;){ok[pat|s]=0;if(!s)break;s=(s-1)&free;}};
 for(int x=ends[0];x;x&=x-1)if(cs.size()==1)reject(x&-x);else for(int y=ends[1];y;y&=y-1)reject((x&-x)|(y&-y));
 }return ok;
}
bool trap(const G&a,int U,int k){
 int n=a.size(),cl[24],T[24][24],Q[24][24],I[24][24];
 for(int i=0;i<n;++i)cl[i]=a[i]|(1<<i);
 if(k==1){
 for(int i=0;i<n;++i)if(!(T[i][0]=U&~cl[i]))return false;
 for(;;){for(int i=0;i<n;++i){int u=0;for(int s=T[i][0];s;s&=s-1)u|=cl[ix(s)];Q[i][0]=u;}
 bool ch=false;for(int i=0;i<n;++i){int u=T[i][0];for(int s=cl[i];s;s&=s-1)u&=Q[ix(s)][0];if(!u)return false;ch|=u!=T[i][0];T[i][0]=u;}if(!ch)return true;}}
 for(int i=0;i<n;++i)for(int j=0;j<=i;++j){int u=U&~(cl[i]|cl[j]);if(!u)return false;T[i][j]=T[j][i]=u;}
 for(;;){for(int i=0;i<n;++i)for(int j=0;j<=i;++j){int u=0;for(int s=T[i][j];s;s&=s-1)u|=cl[ix(s)];Q[i][j]=Q[j][i]=u;}
 for(int i=0;i<n;++i)for(int j=0;j<n;++j){int u=U;for(int s=cl[i];s&&u;s&=s-1)u&=Q[ix(s)][j];I[i][j]=u;}
 bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<=i;++j){int u=T[i][j];for(int s=cl[j];s&&u;s&=s-1)u&=I[i][ix(s)];if(!u)return false;ch|=u!=T[i][j];T[i][j]=T[j][i]=u;}if(!ch)return true;}
}
K canon(const G&a,G cells){
 for(;;){G ref;
 for(int C:cells){
 if(!(C&(C-1))){ref.push_back(C);continue;}map<K,int> groups;
 for(int s=C;s;s&=s-1){int i=ix(s);K k=0;for(int D:cells)k=(k<<4)|pc(a[i]&D);groups[k]|=1<<i;}for(auto kv:groups)ref.push_back(kv.second);
 }if(ref.size()==cells.size())break;cells.swap(ref);}
 int at=-1;
 for(int i=0;i<(int)cells.size();++i)if(pc(cells[i])>1&&(at<0||pc(cells[i])<pc(cells[at])))at=i;
 if(at<0){K k=0;for(int i=1;i<(int)cells.size();++i)for(int j=0;j<i;++j)k=2*k+bool(a[ix(cells[i])]&cells[j]);return k;}
 K best=~K(0);int tried=0,C=cells[at];
 for(int s=C;s;s&=s-1){int b=s&-s,i=ix(b);bool twin=false;
 for(int t=tried;t;t&=t-1)if(!((a[i]^a[ix(t)])&~(b|(t&-t)))){twin=true;break;}
 if(twin)continue;tried|=b;G next=cells;next[at]=b;next.insert(next.begin()+at+1,C^b);best=min(best,canon(a,next));}return best;
}
extern "C" int getseed(int num,int*data,int*out){
 unordered_map<K,G> next;
 for(int p=0;p<num;++p){G a(data+7*p,data+7*(p+1));int allow=0;auto ok=rows(a,false);
 for(int i=0;i<7;++i)if(pc(a[i])<6)allow|=1<<i;
 for(int s=allow;s;s=(s-1)&allow)if(pc(s)<=6&&ok[s]){G b=grow(a,s);next.emplace(canon(b,{255}),b);}}
 vector<G> ans;for(auto&kv:next)ans.push_back(kv.second);sort(ans.begin(),ans.end());
 copy(ans.at(1772).begin(),ans.at(1772).end(),out);return ans.size();
}
extern "C" int getrows(int n,int*a,int d,int mode,int*out){
 G A(a,a+n);int F=(1<<n)-1,allow=0,count=0;for(int i=0;i<n;++i){if(pc(a[i])>d)return 0;if(pc(a[i])<d)allow|=1<<i;}
 auto ok=rows(A,mode!=0);G cs=comps(A,F);
 for(int s=allow;s;s=(s-1)&allow)if(ok[s]&&pc(s)+(mode!=0)<=d){
 G g=grow(A,s);bool good=true;
 if(mode==0)good=trap(g,(F<<1)|1,2);
 if(mode==1)for(int c:cs)if(!trap(g,c,1)){good=false;break;}
 if(mode==2)good=trap(g,F,2);
 if(good)out[count++]=s;
 }return count;
}
extern "C" int evades(int n,int*a,int U,int k){return trap(G(a,a+n),U,k);}
'''
td=tempfile.TemporaryDirectory()
path=os.path.join(td.name,"inner.cpp")
so=os.path.join(td.name,"inner.so")
with open(path,"w") as f:f.write(src)
subprocess.run([shutil.which("c++"),"-O3","-shared","-fPIC","-std=c++17",path,"-o",so],check=True)
lib=ct.CDLL(so)
def arr(a):return (ct.c_int*len(a))(*a)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def masks(g):return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
def graph(A):return nx.from_dict_of_lists({i:list(bits(a)) for i,a in enumerate(A)})
def grow(A,s):return tuple(a|(((s>>i)&1)<<len(A)) for i,a in enumerate(A))+(s,)
def paths6(A):
    def go(p,block):
        if len(p)==6:
            if p[0]<p[-1]:yield p
            return
        i=p[-1]
        for j in bits(A[i]&~block):yield from go(p+(j,),block|A[i]|1<<i)
    for i in range(len(A)):yield from go((i,),1<<i)
def rows(A,d,mode):
    out=(ct.c_int*(1<<len(A)))()
    n=lib.getrows(len(A),arr(A),d,mode,out)
    return sorted(out[:n])
def evades(A,k):return lib.evades(len(A),arr(A),(1<<len(A))-1,k)
def delete(A,v):return tuple((a&((1<<v)-1))|((a>>(v+1))<<v) for i,a in enumerate(A) if i!=v)
def connected(A):
    c=1
    while True:
        t=c
        for i in bits(c):t|=A[i]
        if t==c:return c.bit_count()==len(A)
        c=t

# All the as-yet uncovered 16-vertex hard-parent residuals are extensions
# of these six graphs or of a graph from the one interrupted order-15 seed.
known=[
 (7698,26757,12842,23684,28833,19540,15008,1626,32256,16837,8617,363,349,1366,826),
 (10294,29825,5673,26820,23169,17989,14504,1626,32256,8628,2470,1369,16726,843,4410),
 (10294,29825,5673,26820,23169,17989,14504,1626,32256,8628,2470,1369,342,843,314),
 (20570,3605,28802,27777,9763,22672,14977,1644,32256,16850,4506,362,1381,348,813),
 (17506,10373,5194,18580,9320,6289,2581,1578,32256,29120,405,362,25380,21266,13065),
 (29826,6173,27266,17986,9762,22672,14472,1637,32256,4508,2457,1382,867,341,301)]
atlas=[(idx,masks(g)) for idx,g in enumerate(nx.graph_atlas_g()) if len(g)==7 and nx.is_connected(g)]
atlas=[(idx,A) for idx,A in atlas if not next(paths6(A),None)]
out=(ct.c_int*8)()
order8=lib.getseed(len(atlas),arr([v for _,A in atlas for v in A]),out)
B8=tuple(out)
print("reconstructed order-eight seed count and seed 1772:",order8,B8,flush=True)
assert order8==8602

class Reps:
    def __init__(self):self.b={};self.items=[]
    def add(self,A):
        k=tuple(sorted((a.bit_count(),sum((a&A[j]).bit_count() for j in bits(a))) for a in A))
        g=graph(A)
        b=self.b.setdefault(k,[])
        if any(nx.is_isomorphic(g,h) for h in b):return False
        b.append(g);self.items.append(A);return True
parents=Reps()
for A in known:parents.add(A)
def survey(A,d):
    S=rows(A,d,2)
    if not S:return "no_row"
    for z in range(1,1<<len(A)):
        c=sum(d-A[i].bit_count() for i in bits(z))
        if min((s&z).bit_count() for s in S)*d>c:return "capacity"
    print("OPEN positive residual",d,A,S,flush=True)
    return "open"

def solve_seed(B,d,paired,deadline):
    w=len(B);core=w+1+d
    # In a paired search, y is a representative neighbor of the other guard.
    # It is available to the two roaming cops, but not to the robber.
    n=core+int(paired)
    X=list(range(w+1,core));y=core
    S=rows(B,d,1)
    stats=Counter()
    if not S:return [],True,stats
    bfull=(1<<w)-1
    if paired:
        assert d==w==7
        # Both sides require seven nonempty rows from S.
        for z in range(1,1<<w):
            if 2*d*min((s&z).bit_count() for s in S)>sum(d-B[i].bit_count() for i in bits(z)):
                stats["joint_capacity"]=1
                return [],True,stats
    F=[[1]];top=1
    def var():
        nonlocal top
        top+=1
        return top
    def add(*ls):
        if 1 not in ls:F.append([v for v in ls if v!=-1])
    def atmost(ls,k):
        nonlocal top
        k-=ls.count(1);vs=[u for u in ls if abs(u)>1]
        if k<0:add();return
        if k>=len(vs):return
        if k==0:
            for u in vs:add(-u)
            return
        c=CardEnc.atmost(vs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top=c.nv;F.extend(c.clauses)
    def conj(a,b):
        if -1 in (a,b) or a==-b:return -1
        if a==1:return b
        if b==1 or a==b:return a
        u=var();add(-u,a);add(-u,b);return u
    def lex(a,b):
        eq=1
        for u,v in zip(a,b):
            if u==v:continue
            add(-eq,-u,v)
            t=var();add(-eq,u,v,t);add(-eq,-u,-v,t);eq=t
    def constrain(vs,allowed):
        for s in range(1<<len(vs)):
            if s not in allowed:add(*(-v if s>>i&1 else v for i,v in enumerate(vs)))
    S=set(S)
    G=graph(B)
    first=set(S)
    for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        first={s for s in first if s<=sum(1<<p[i] for i in bits(s))}
    E=[[1]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        if j<w:e=1 if B[i]>>j&1 else -1
        elif w in (i,j):e=1 if j in X else -1
        elif i<w:
            ts={s>>i&1 for s in (first if j==X[0] else S)}
            e=var() if len(ts)==2 else (1 if 1 in ts else -1)
        else:e=var()
        E[i][j]=E[j][i]=e
    for j in X+([y] if paired else []):
        constrain(E[j][:w],first if j==X[0] else S)
    for i in range(n):
        atmost([e for j,e in enumerate(E[i]) if j!=i],d-int(paired and i==y))
    for a,b in combinations(X,2):
        vs=list(reversed(range(w)))+[i for i in X if i not in (a,b)]
        lex([E[a][j] for j in vs],[E[b][j] for j in vs])
    for a in range(core):
        for b in range(core):
            if a!=b:add(*(conj(E[a][j],-E[b][j]) for j in range(core) if j not in (a,b)))
    if paired:
        # Model the other six rows into B without even requiring their
        # edges to X. Both restricted residuals have no hard parent:
        # all hard-parent 15-vertex residuals were excluded at outer degree 7.
        Y=[E[y][:w]]+[[var() for i in range(w)] for j in range(d-1)]
        for row in Y[1:]:constrain(row,S)
        for a,b in zip(Y,Y[1:]):lex(a[::-1],b[::-1])
        for i in range(w):
            atmost([E[x][i] for x in X]+[row[i] for row in Y],d-B[i].bit_count())
            for j in range(w):
                if i!=j and not (B[i]&~(B[j]|(1<<j))):
                    add(*(conj(row[i],-row[j]) for row in Y))
        # Orient the interchangeable roots so X uses no more B-incidences
        # than Y. This does not depend on which vertex is first within Y.
        atmost([E[x][i] for x in X for i in range(w)],
               sum(d-a.bit_count() for a in B)//2)
    if [] in F:return [],True,stats
    # A witness for evasion against unrestricted cops in the core; in paired
    # mode also permit either cop to use y. Factoring ordered cop moves
    # avoids a quartic transition table. Passes are the diagonal entries.
    T={};P={};I={}
    for a in range(n):
        for b in range(a,n):
            ts=[]
            for r in range(core):
                t=-1 if 1 in (E[a][r],E[b][r]) else var()
                T[a,b,r]=T[b,a,r]=t
                P[a,b,r]=P[b,a,r]=var()
                if t!=-1:
                    add(-t,-E[a][r]);add(-t,-E[b][r]);ts.append(t)
            add(*ts)
    for a in range(n):
        for b in range(n):
            for r in range(core):I[a,b,r]=var()
    for a in range(n):
        for b in range(n):
            for r in range(core):
                t=T[a,b,r];u=I[a,b,r]
                for j,e in enumerate(E[a]):
                    if e!=-1 and t!=-1:add(-t,-e,I[j,b,r])
                for j,e in enumerate(E[b]):
                    if e!=-1:add(-u,-e,P[a,j,r])
                if a<=b:add(-P[a,b,r],*(conj(E[r][j],T[a,b,j]) for j in range(core)))
    found=[]
    with Solver(name="cadical195",bootstrap_with=F) as solver:
        def block(model,vs):
            solver.add_clause([-E[i][j] if E[i][j] in model else E[i][j]
                               for i,j in combinations(vs,2) if E[i][j]>1])
        while time.monotonic()<deadline:
            solver.conf_budget(1800)
            sat=solver.solve_limited()
            if sat is None:continue
            if not sat:return found,True,stats
            model=set(solver.get_model())
            A=tuple(sum(1<<j for j in range(n) if i!=j and E[i][j] in model) for i in range(n))
            H=grow(A,1<<y) if paired else A
            bad=list(paths6(H))
            if bad:
                stats["P6_models"]+=1
                for p in bad:
                    solver.add_clause([(-E[p[i]][p[j]] if j==i+1 else E[p[i]][p[j]])
                                       for i,j in combinations(range(6),2)
                                       if max(p[i],p[j])<n and abs(E[p[i]][p[j]])>1])
                continue
            R=tuple(a&((1<<core)-1) for a in A[:core])
            # Block the whole induced parent, not just this extension.
            for v in range(core):
                J=delete(R,v)
                if connected(J) and evades(J,2):
                    stats["hard_parent_cuts"]+=1
                    block(model,[j for j in range(core) if j!=v]);break
            else:
                assert evades(R,2)
                found.append(R);stats["no_parent_models"]+=1
                block(model,range(core))
    return found,False,stats

ans,done,ledger=solve_seed(B8,6,False,time.monotonic()+26)
for R in ans:
    if parents.add(R):print("additional 15-parent",R,"outer7",survey(R,7),flush=True)
print("outer7 inner6 seed1772 exhausted",done,dict(ledger),"total no-parent classes",len(parents.items),flush=True)
layer=Reps();tested=0
for R in parents.items:
    for s in rows(R,6,0):
        tested+=1
        layer.add(grow(R,s))
print("outer6 previously uncovered parent family: labeled hard extensions",
      tested,"distinct",len(layer.items),"outer ledger",dict(Counter(survey(A,6) for A in layer.items)),flush=True)

deadline=start+277
jobs=[(idx,B) for idx,B in atlas if evades(B,1)]
# Try the tight-capacity seeds first; a per-instance budget preserves
# an explicit list of all cases not proved UNSAT.
jobs.sort(key=lambda t:(-sum(a.bit_count() for a in t[1]),t[0]))
stat=Counter();pending=[];visited=0;reps=Reps()
for idx,B in jobs:
    if time.monotonic()>=deadline:
        pending.append(idx);continue
    visited+=1
    ans,done,h=solve_seed(B,7,True,min(deadline,time.monotonic()+1.15))
    stat.update(h)
    if not done:pending.append(idx)
    for R in ans:
        if reps.add(R):stat["outer_"+survey(R,7)]+=1
print("outer7 inner7 paired-root census: hard seeds",len(jobs),"visited",visited,
      "exhausted",len(jobs)-len(pending),"distinct positive cores",len(reps.items),
      "ledger",dict(stat),"unfinished graph_atlas_g indices",pending,flush=True)
td.cleanup()
```
