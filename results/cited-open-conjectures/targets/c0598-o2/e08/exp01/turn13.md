```python
import itertools as I, time, subprocess, tempfile
from pathlib import Path
from collections import defaultdict
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

# Enumerate the degree-seven fold-free order-15 cores themselves, rather
# than only ruling out their completions by using the opposite center.
src=r'''
#include <iostream>
#include <string>
using namespace std;
using M=unsigned;
M b(int i){return 1u<<i;}
int pc(M m){return __builtin_popcount(m);}
int ix(M m){return __builtin_ctz(m);}
M pop(M&m){M c=m&-m;m^=c;return c;}
struct G{
 int n=0;M a[16]{};
 void add(M x){a[n]=x;while(x)a[ix(pop(x))]|=b(n);++n;}
 void undo(){--n;M x=a[n];while(x)a[ix(pop(x))]^=b(n);a[n]=0;}
 M comp(M m)const{M s=m&-m,r=s;while(r){M z=0;while(r)z|=a[ix(pop(r))];r=z&m&~s;s|=r;}return s;}
 bool path(int u)const{M A=a[u],ii=A;while(ii){M i=pop(ii),B=a[ix(i)],jj=B&~(A|b(u));
  while(jj){M j=pop(jj),C=a[ix(j)],kk=C&~(A|B|i|b(u));while(kk){
   M k=pop(kk),D=a[ix(k)],l=A&~(B|C|D),r=D&~(A|B|C),far=(b(n)-1)&~(A|B|C|D);
   while(l){M e=a[ix(pop(l))];if((e&far)||(r&~e))return true;}
   while(r)if(a[ix(pop(r))]&far)return true;
  }}
 }return false;}
 bool res(M f)const{M s[16],d[16];for(int i=0;i<n;++i)if(!(s[i]=f&~(a[i]|b(i))))return false;
  for(;;){for(int i=0;i<n;++i){M x=s[i],m=x;while(x)m|=a[ix(pop(x))];d[i]=m;}
   bool ch=false;for(int i=0;i<n;++i){M x=a[i]|b(i),m=s[i];while(x&&m)m&=d[ix(pop(x))];
    if(!m)return false;ch|=m!=s[i];s[i]=m;}if(!ch)return true;}
 }
};
int main(){string s;while(cin>>s){G g;int k=0;for(int j=0;j<7;++j){M x=0;for(int i=0;i<j;++i,++k)
 if((s[1+k/6]-63)>>(5-k%6)&1)x|=b(i);g.add(x);}
 bool ok=true;for(int i=0;i<7;++i)if(!g.a[i]||g.path(i))ok=false;if(!ok)continue;
 M H=0;for(M t=127;t;){M c=g.comp(t);t^=c;if(g.res(c))H=c;}if(!H)continue;g.add(0);
 int a[128],len=0;for(M x=1;x<127;++x){g.add(x|128);if(!g.path(8)&&g.res(H))a[len++]=x;g.undo();}
 cout<<s<<" "<<H<<" "<<len;for(int i=0;i<len;++i)cout<<" "<<a[i];cout<<" ";
 for(int i=0;i<len;++i){g.add(a[i]|128);for(int j=i;j<len;++j){int opt=0;
 for(int e=0;e<2;++e){g.add(a[j]|128|(e<<8));ok=true;
 for(int t=0;t<10;++t)if(pc(g.a[t])>7)ok=false;
 if(ok&&!g.path(9)&&g.res(H))opt|=1<<e;g.undo();}
 cout<<char('0'+opt);}g.undo();}cout<<"\n";
}}
'''
def prepare():
    rows=[nx.to_graph6_bytes(g,header=False).decode().strip() for g in nx.graph_atlas_g() if len(g)==7]
    with tempfile.TemporaryDirectory() as td:
        p=Path(td);(p/"q.cpp").write_text(src)
        subprocess.run(["g++","-O3","-std=c++17","q.cpp","-o","q"],cwd=p,check=True)
        s=subprocess.run(["./q"],cwd=p,input="\n".join(rows),text=True,check=True,capture_output=True).stdout
    jobs=[]
    for row in s.splitlines():
        c,H,n,*r=row.split();n=int(n);vs=tuple(map(int,r[:n]))
        opt={xy:int(o) for xy,o in zip(I.combinations_with_replacement(vs,2),r[n] if n else "")}
        jobs.append((c,int(H),vs,opt))
    return jobs

class Form:
    def __init__(self):self.n=1;self.cs=[[1]]
    def var(self):self.n+=1;return self.n
    def cl(self,*ls):
        if 1 in ls:return
        s={x for x in ls if x!=-1}
        if not any(-x in s for x in s):self.cs.append(list(s))
    def both(self,x,y):
        if -1 in (x,y) or x==-y:return -1
        if x==1 or y==x:return y
        if y==1:return x
        z=self.var();self.cs.extend([[-z,x],[-z,y],[z,-x,-y]]);return z

R=range(15);J=range(7);T=range(8,15);w=7
f=Form();E=[[1]*15 for i in R]
for j in R:
    for i in range(j):
        E[i][j]=E[j][i]=(-1 if j==w else 1 if i==w else f.var())
for i in R:
    row=[E[i][j] for j in R if i!=j]
    xs=[x for x in row if x>1];k=7-row.count(1)
    if k<len(xs):
        a=CardEnc.atmost(xs,bound=k,top_id=f.n,encoding=EncType.seqcounter)
        f.n=max(f.n,a.nv);f.cs.extend(a.clauses)
P={}
for i in T:
    for x in range(1,127):
        z=P[i,x]=f.var()
        for j in J:f.cl(-z,E[i][j] if x>>j&1 else -E[i][j])
for i,j in zip(T,list(T)[1:]):
    eq=1
    for t in list(reversed(J))+[u for u in T if u not in (i,j)]:
        x,y=E[i][t],E[j][t]
        f.cl(-eq,-x,y);z=f.var();f.cl(-eq,x,y,z);f.cl(-eq,-x,-y,z);eq=z
for i,j in I.permutations(R,2):
    f.cl(*(f.both(E[i][r],-E[j][r]) for r in R if r not in (i,j)))
S={};Q={};L={}
for i,j in I.combinations_with_replacement(R,2):
    ss=[]
    for r in R:
        s=-1 if 1 in (E[i][r],E[j][r]) else f.var()
        S[i,j,r]=S[j,i,r]=s;ss.append(s)
        if s!=-1:f.cl(-s,-E[i][r]);f.cl(-s,-E[j][r])
    f.cl(*ss)
    for r in R:
        q=f.var();Q[i,j,r]=Q[j,i,r]=q
        f.cl(-q,*(f.both(E[r][v],S[i,j,v]) for v in R))
for i,j,r in I.product(R,repeat=3):
    l=L[i,j,r]=f.var()
    for v in R:
        if E[j][v]!=-1:f.cl(-l,-E[j][v],Q[i,v,r])
for i,j in I.combinations_with_replacement(R,2):
    for r in R:
        s=S[i,j,r]
        if s!=-1:
            for v in R:
                if E[i][v]!=-1:f.cl(-s,-E[i][v],L[v,j,r])

def paths(a):
    def go(t,free):
        if len(t)==6:
            if t[0]<t[-1]:yield t
            return
        i=t[-1];xs=a[i]&free
        while xs:
            z=xs&-xs;xs^=z
            yield from go(t+(z.bit_length()-1,),free&~(a[i]|z))
    for i in R:yield from go((i,),32767^(1<<i))

catalog=defaultdict(list)
def accept(a):
    g=nx.Graph();g.add_nodes_from(R);g.add_edges_from((i,j) for i in R for j in range(i) if a[i]>>j&1)
    assert nx.is_connected(g)
    bucket=catalog[tuple(sorted(x.bit_count() for x in a))]
    if not any(nx.is_isomorphic(g,h) for h in bucket):
        bucket.append(g)
        print("CORE",nx.to_graph6_bytes(g,header=False).strip().decode(),flush=True)

def job(task,limit):
    c,H,ms,opt=task
    if not ms:return True,0,0
    jg=nx.from_graph6_bytes(c.encode())
    comps=list(nx.connected_components(jg))
    cs=[]
    for i,j in I.combinations(J,2):cs.append([E[i][j] if jg.has_edge(i,j) else -E[i][j]])
    for comp in comps:cs.append([E[i][j] for i in comp for j in T])
    for i in R:
        for r in J:
            if not H>>r&1 and S[w,i,r]!=-1:cs.append([-S[w,i,r]])
    for i in T:cs.append([P[i,x] for x in ms])
    for p,x in enumerate(ms):
        for e in range(2):
            allowed=[y for y in ms[p:] if opt[x,y]&(1<<e)]
            if len(allowed)==len(ms)-p:continue
            for i,j in I.combinations(T,2):
                cs.append([-P[i,x],-E[i][j] if e else E[i][j]]+[P[j,y] for y in allowed])
    hit=bad=0;end=time.monotonic()+limit
    with Solver(name="cadical195",bootstrap_with=f.cs) as sol:
        sol.append_formula(cs)
        while time.monotonic()<end:
            sol.conf_budget(600)
            z=sol.solve_limited()
            if z is None:continue
            if not z:return True,hit,bad
            model=set(sol.get_model())
            a=[sum(1<<j for j in R if j!=i and E[i][j] in model) for i in R]
            cuts=set()
            for t in paths(a):
                cut=frozenset((-E[t[i]][t[j]] if j==i+1 else E[t[i]][t[j]])
                    for j in range(6) for i in range(j)
                    if E[t[i]][t[j]]>1 and max(t[i],t[j])>=8)
                cuts.add(cut)
            if cuts:
                for cut in cuts:sol.add_clause(list(cut))
                bad+=1
            else:
                accept(a);hit+=1
                sol.add_clause([(-E[i][j] if a[i]>>j&1 else E[i][j])
                               for i in T for j in range(i) if j!=w])
    return False,hit,bad

jobs=prepare();print("Connected-core census: root-complement jobs",len(jobs),flush=True)
start=time.monotonic();pending=[];done=hits=bad=0
for pos,t in enumerate(jobs):
    if time.monotonic()-start>246:
        pending.extend(j[0] for j in jobs[pos:]);break
    z,h,q=job(t,1.1);hits+=h;bad+=q
    if z:done+=1
    else:pending.append(t[0])
    if (pos+1)%100==0:print("processed",pos+1,"completed",done,"elapsed",round(time.monotonic()-start),flush=True)
print("COMPLETE",done,"PENDING",len(pending),"HITS",hits,"bad models",bad,
      "nonisomorphic",sum(map(len,catalog.values())),flush=True)
print("pending graph6:"," ".join(pending),flush=True)
```
