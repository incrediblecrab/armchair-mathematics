```python
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Timer
from time import monotonic
from hashlib import sha256
import gc, random, subprocess
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Resolve the overlap before choosing private layer matchings. A row common
# to the two radius-three balls cannot be covered by a private column.
I = bytes(range(16))
E = list(combinations(I, 2))
def perm(*cs):
    p = bytearray(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]): p[i]=j
    return bytes(p)
def table(q): return q+bytes(range(16,256))
def inv(q): return bytes(q.index(i) for i in I)
def ball(x):
    p=bytearray(x)
    for i,j in E:
        p[i],p[j]=p[j],p[i]
        yield bytes(p)
        p[i],p[j]=p[j],p[i]
def typ(p):
    seen=0; a=[]
    for i in I:
        if seen>>i&1: continue
        n=0
        while not seen>>i&1:
            seen|=1<<i
            i=p[i]; n+=1
        if n>1: a.append(n)
    return tuple(sorted(a,reverse=True))
def ms(v):
    if not v:
        yield ()
    else:
        for j in range(1,len(v)):
            for t in ms(v[1:j]+v[j+1:]): yield ((v[0],v[j]),)+t
R={perm(e):0 for e in E}
for v in combinations(I,4):
    for p in permutations(v[1:]): R[perm((v[0],)+p)]=1
for a in combinations(I,3):
    for e in E:
        if set(a).isdisjoint(e):
            R[perm(a,e)]=R[perm(a[::-1],e)]=2
for v in combinations(I,6):
    for m in ms(v): R[perm(*m)]=3
assert Counter(R.values())=={0:120,1:10920,2:87360,3:120120}

def core(b,q):
    rng=random.Random(17300+b)
    qi=table(inv(q)); qt=table(q)
    S={s:(v,R[z]) for s,v in R.items() if (z:=s.translate(qi)) in R}
    covered=set(ball(I))|set(ball(q))
    assert len(covered)==240
    required=sorted(S.keys()-covered)
    T={}; neigh={}; vars={}
    for s in required:
        v=[]
        for x in ball(s):
            if min(sum(a!=c for a,c in zip(x,p)) for p in (I,q))<5: continue
            if x not in vars:
                k=vars[x]=len(vars)+1
                T[k]=(typ(x),typ(x.translate(qi)))
            v.append(vars[x])
        neigh[s]=v
    pre={(4,2),(3,2,2)}
    pure={k for k,t in T.items() if t==((2,2,2,2),)*2}
    xs=[None]+list(vars)
    # A two-edge cut is closed if both middle permutations are distance
    # two from their roots: every one of its 66 triple rows is then shared.
    closed=[[],[]]
    for r,rt in enumerate((table(I),qt)):
        for v in combinations(I,4):
            for m in ms(v):
                y=perm(*m).translate(rt)
                if typ(y.translate(qi) if not r else y) not in ((3,),(2,2)): continue
                faces=[perm(*m,e).translate(rt) for e in E if set(v).isdisjoint(e)]
                assert len(faces)==66 and all(s in S and S[s][r]==3 for s in faces)
                closed[r].append(faces)
    print("branch",b,"shared odd rows by types",sorted(Counter(S.values()).items()),
          "uncovered by pins",len(required),"eligible columns",len(T),
          "deferred four/four",len(pure),"closed two-edge cuts",list(map(len,closed)),flush=True)
    pool=IDPool(start_from=len(T)+1)
    def amo(so,l):
        if len(l)>1:
            so.append_formula(CardEnc.atmost(l,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    def even(so,v,constant):
        if not v:
            if constant: so.add_clause([])
            return
        a=v[0]
        for c in v[1:]:
            z=pool.id()
            for u,w,t in ((a,c,-z),(a,-c,z),(-a,c,z),(-a,-c,-z)):
                so.add_clause([u,w,t])
            a=z
        so.add_clause([a if constant else -a])
    # Thin only the trial domain. An UNSAT or timeout here excludes no branch.
    # Do not freeze any (4) owner. The second stage may revise the first model.
    keep=set()
    for s in required:
        p=[v for v in neigh[s] if v not in pure]
        f=[v for v in neigh[s] if v in pure]
        keep.update(rng.sample(p,min(32,len(p))))
        keep.update(rng.sample(f,min(16,len(f))))
    so=Solver(name="cadical195")
    for s in required:
        p=[v for v in neigh[s] if v in keep and v not in pure]
        amo(so,p)
        if min(S[s])<3: so.add_clause(p)
    for r in range(2):
        hv={}
        for faces in closed[r]:
            v=[]; c=0
            for s in faces:
                if s in covered:
                    x=next(x for x in (I,q) if x in set(ball(s)))
                    c^=typ(x if not r else x.translate(qi)) in pre
                else:
                    if s not in hv:
                        p=[k for k in neigh[s] if k in keep and T[k][r] in pre]
                        h=hv[s]=pool.id()
                        so.add_clause([-h]+p)
                        for k in p: so.add_clause([-k,h])
                    v.append(hv[s])
            even(so,v,c)
    hard=set()
    def solve_stage(stage,sec):
        end=monotonic()+sec
        for it in range(180):
            if monotonic()>end: break
            # A bounded conflict call is interruption-independent.
            so.conf_budget(12000)
            res=so.solve_limited()
            if res is None: continue
            if not res:
                print("trial-domain UNSAT at stage",stage,flush=True)
                return
            model=[k for k in so.get_model() if 0<k<=len(T) and k in keep and
                   (stage or k not in pure)]
            C={I,q}|{xs[k] for k in model}
            seen=set(); dup=set()
            for x in C:
                for s in ball(x):
                    if s in seen: dup.add(s)
                    seen.add(s)
            if it in (0,1,5,15) or not dup:
                print("stage",stage,"iteration",it,"centers",len(C),"collision rows",len(dup),flush=True)
            if not dup:
                assert len(seen)==120*len(C)
                assert all(s in seen for s in required if stage or min(S[s])<3)
                for r in range(2):
                    hz={s for x in C if typ(x if not r else x.translate(qi)) in pre for s in ball(x)}
                    assert all(len(set(f)&hz)%2==0 for f in closed[r])
                return C
            for s in sorted(dup):
                # Include deferred columns in separated distance conflicts.
                if s in hard: raise AssertionError("repeated collision")
                hard.add(s)
                amo(so,[k for x in ball(s) if (k:=vars.get(x)) in keep])
        print("stage",stage,"budget exhausted without contradiction",flush=True)
    first=solve_stage(0,32)
    for s in required:
        if S[s]!=(3,3): continue
        v=[k for k in neigh[s] if k in keep]
        so.add_clause(v); amo(so,v)
    C=solve_stage(1,43)
    so.delete()
    if C is not None:
        print("overlap certificate",len(C),120*len(C),
              sha256(b''.join(sorted(C))).hexdigest(),flush=True)
        for r in range(2):
            rt=table(I) if not r else qt
            cnt=Counter()
            for a in combinations(I,3):
                for t in (a,a[::-1]):
                    n=sum(perm(t,e).translate(rt) in S for e in E if set(t).isdisjoint(e))
                    if n==78: cnt["whole layers"]+=1
            print("root",r,dict(cnt),flush=True)
    return C

cpp=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;using P=uint64_t;const P I=0xfedcba9876543210ULL;
int im(P x,int i){return (x>>(4*i))&15;}
P sw(P x,int i,int j){P a=im(x,i)^im(x,j);return x^(a<<(4*i))^(a<<(4*j));}
P mul(P x,P y){P z=0;for(int i=0;i<16;i++)z|=P(im(y,im(x,i)))<<(4*i);return z;}
P iv(P x){P z=0;for(int i=0;i<16;i++)z|=P(i)<<(4*im(x,i));return z;}
P cy(vector<int>a){P z=I;for(unsigned i=0;i<a.size();i++)z^=P(a[i]^a[(i+1)%a.size()])<<(4*a[i]);return z;}
int ty(P x){int vis=0,k=0;for(int i=0;i<16;i++)if(!(vis>>i&1)){int j=i,l=0;
do{vis|=1<<j;j=im(x,j);l++;}while(j!=i);if(l>5)return -1;if(l>1)k+=1<<(3*(l-2));}return k;}
vector<pair<int,int>> E;int em[120],eid[16][16];
struct Tr{P x;int m;};vector<Tr>A;map<P,int> aid;
int outer(P z){for(int i=0;i<16;i++){int j=im(z,i);if(j>i&&im(z,j)==i)return eid[i][j];}return -1;}
struct Hits{
 static const int N=1<<22;vector<P>K=vector<P>(N),V=vector<P>(N);int size=0;
 int home(P z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;return (z*0x94d049bb133111ebULL)>>42;}
 int pos(P x){int i=home(x);while(K[i]&&K[i]!=x)i=(i+1)&(N-1);return i;}
 P get(P x){return V[pos(x)];}
 void put(P x,P y){int i=pos(x);assert(!K[i]);K[i]=x;V[i]=y;size++;assert(size<N*0.84);}
 void erase(P x){int i=pos(x);assert(K[i]);int j=i;
 for(;;){j=(j+1)&(N-1);if(!K[j])break;int h=home(K[j]);if(((i-h)&(N-1))<((j-h)&(N-1))){K[i]=K[j];V[i]=V[j];i=j;}}
 K[i]=V[i]=0;size--;}
};
struct Row{P x;int r,m;};
int main(int argc,char**argv){
 setbuf(stdout,nullptr);int branch=atoi(argv[1]);mt19937 g(17390+branch);
 P q=branch?sw(cy({0,1,2,3}),4,5):cy({0,1,2,3,4}),qi=iv(q);
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){int k=E.size();em[k]=(1<<i)|(1<<j);eid[i][j]=eid[j][i]=k;E.emplace_back(i,j);}
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++)for(int d:{0,1}){
 P x=d?cy({i,k,j}):cy({i,j,k});aid[x]=A.size();A.push_back({x,(1<<i)|(1<<j)|(1<<k)});}
 auto act=[&](P x,int r){return r?mul(x,q):x;};auto rel=[&](P x,int r){return r?mul(x,qi):x;};
 Hits H;set<P>C,F;
 auto add=[&](P x){assert(C.insert(x).second);for(auto [i,j]:E)H.put(sw(x,i,j),x);};
 auto del=[&](P x){assert(C.erase(x));for(auto [i,j]:E)H.erase(sw(x,i,j));};
 auto legal=[&](P x,P ignore=0){for(auto [i,j]:E){P y=H.get(sw(x,i,j));if(y&&y!=ignore)return false;}return true;};
 FILE*f=fopen(argv[2],"rb");assert(f);P x;while(fread(&x,8,1,f)==1)add(x);fclose(f);
 int n[2]={};for(P x:C)for(int r:{0,1})n[r]+=ty(rel(x,r))==512;
 printf("core five counts %d %d\n",n[0],n[1]);vector<int>v(16);iota(v.begin(),v.end(),0);
 for(int k=0;k<200000&&(n[0]<910||n[1]<910);k++){
 int r=n[0]>=910?1:n[1]>=910?0:k%2;shuffle(v.begin(),v.end(),g);
 P x=act(cy({v[0],v[1],v[2],v[3],v[4]}),r);int t=ty(rel(x,1-r))==512;
 if(n[1-r]+t>910||!legal(x))continue;add(x);n[r]++;n[1-r]+=t;}
 assert(n[0]==910&&n[1]==910);
 // Before assigning the remaining four-cycle owners, route the predicted
 // layer parities. The 39 virtual four-cycle extensions of a triangle
 // contribute 1 mod 2. A five-cycle deletes each triangle zero or twice.
 for(int r:{0,1}){
 vector<int>od(1120,1),order(1120);vector<vector<int>> G(1120);
 for(P x:C){P z=rel(x,r);int t=ty(z);
 if(t==512)for(auto [i,j]:E){P s=sw(z,i,j);if(ty(s)==9){auto [u,w]=E[outer(s)];od[aid.at(sw(s,u,w))]^=1;}}
 if(t==16)for(int i=0;i<16;i++){int j=im(z,i),k=im(z,j);
 if(j>i&&k>i&&im(z,k)==i)od[aid.at(cy({i,j,k}))]^=1;}}
 auto key=[&](int a,int b){return act(A[a].x^A[b].x^I,r);};
 for(int a=0;a<1120;a++)for(int b=0;b<a;b++)if(!(A[a].m&A[b].m)){
 P x=key(a,b);int t=ty(rel(x,1-r));if(t==512||t==16||!legal(x))continue;G[a].push_back(b);G[b].push_back(a);}
 for(auto &u:G)shuffle(u.begin(),u.end(),g);
 iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),g);
 stable_sort(order.begin(),order.end(),[&](int a,int b){return G[a].size()<G[b].size();});
 for(int pass=0;pass<2;pass++)for(int a:order)if(od[a]){
 vector<int>p(1120,-1),que{a};p[a]=a;int end=-1;
 for(unsigned i=0;i<que.size()&&end<0;i++){int u=que[i];for(int w:G[u])if(p[w]<0&&legal(key(u,w))){
 p[w]=u;if(od[w]){end=w;break;}que.push_back(w);}}
 if(end<0)continue;vector<P>tmp;bool ok=true;
 for(int u=end;u!=a;u=p[u]){P x=key(u,p[u]);if(!legal(x)){ok=false;break;}add(x);tmp.push_back(x);}
 if(ok){od[a]=od[end]=0;}else for(P x:tmp)del(x);}
 int n33=0;for(P x:C)n33+=ty(rel(x,r))==16;
 // One 3-cycle in this graph adds three centers and preserves every parity.
 for(int i=0;i<50000&&n33%4!=3;i++){
 int a=g()%1120;if(G[a].size()<2)continue;
 int u=G[a][g()%G[a].size()],v=G[a][g()%G[a].size()];if(u==v||find(G[u].begin(),G[u].end(),v)==G[u].end())continue;
 vector<P>tmp;for(P x:{key(a,u),key(u,v),key(v,a)}){if(!legal(x))break;add(x);tmp.push_back(x);}
 if(tmp.size()==3)n33+=3;else for(P x:tmp)del(x);}
 printf("root %d routed layer parities; remaining defects %d, 33s %d\n",r,accumulate(od.begin(),od.end(),0),n33);}
 F=C;
 vector<Row>rows;
 for(int r:{0,1})for(int a=0;a<16;a++)for(int b=a+1;b<16;b++)for(int c=b+1;c<16;c++)for(int d=c+1;d<16;d++){
 vector<int>u={b,c,d};do{rows.push_back({act(cy({a,u[0],u[1],u[2]}),r),r,(1<<a)|(1<<b)|(1<<c)|(1<<d)});}while(next_permutation(u.begin(),u.end()));}
 vector<int>ord(120);iota(ord.begin(),ord.end(),0);
 for(int pass=0;pass<60;pass++){
 shuffle(rows.begin(),rows.end(),g);int miss=0,stuck=0;
 for(auto s:rows){if(H.get(s.x))continue;miss++;shuffle(ord.begin(),ord.end(),g);
 P best=0;vector<P>bb;int cost=4;
 for(int k:ord){if(em[k]&s.m)continue;auto [i,j]=E[k];P x=sw(s.x,i,j);int t=ty(rel(x,1-s.r));if(t==512||t==16)continue;
 vector<P>bad;bool ok=true;for(auto [u,v]:E){P y=H.get(sw(x,u,v));if(!y)continue;if(F.count(y)){ok=false;break;}
 if(find(bad.begin(),bad.end(),y)==bad.end())bad.push_back(y);if((int)bad.size()>=cost){ok=false;break;}}
 if(ok){best=x;bb=bad;cost=bad.size();if(!cost)break;}}
 if(best){for(P y:bb)del(y);add(best);}else stuck++;}
 if(!miss||stuck==miss)break;}
 int miss=0;for(auto s:rows)miss+=!H.get(s.x);printf("four-cycle rows still uncovered %d\n",miss);
 for(int r:{0,1}){
 vector<int> h(120);int n42=0,n322=0;
 for(P x:C){P z=rel(x,r);int t=ty(z);if(t==65){n42++;h[outer(z)]++;}n322+=t==10;
 if(t==512)for(int i=0;i<16;i++)if(im(z,i)!=i)h[eid[i][im(z,i)]]++;}
 for(int pass=0;pass<25;pass++){
 vector<P>cols(C.begin(),C.end());shuffle(cols.begin(),cols.end(),g);
 for(P x:cols){if(F.count(x)||!C.count(x))continue;P z=rel(x,r);if(ty(z)!=65)continue;
 int t=ty(rel(x,1-r));if(t==512||t==65||t==16)continue;
 int e=outer(z);if(h[e]%3==1)continue;auto [i,j]=E[e];P s=sw(x,i,j),sr=sw(z,i,j);
 shuffle(ord.begin(),ord.end(),g);for(int f:ord){if(f==e||h[f]%3==1)continue;auto [u,v]=E[f];
 if(im(sr,u)!=u||im(sr,v)!=v)continue;P y=sw(s,u,v);int tt=ty(rel(y,1-r));if(tt==512||tt==65||tt==16||!legal(y,x))continue;
 del(x);add(y);h[e]--;h[f]++;break;}}
 if(all_of(h.begin(),h.end(),[](int k){return k%3==1;}))break;}
 printf("root %d outer-edge load defects %td\n",r,count_if(h.begin(),h.end(),[](int k){return k%3!=1;}));}
 for(int r:{0,1}){int missing=0,odd=0,n42=0,n322=0;
 for(P x:C){int t=ty(rel(x,r));n42+=t==65;n322+=t==10;}
 for(auto a:A){int m=0;for(int e=0;e<120;e++)if(!(em[e]&a.m)){auto [i,j]=E[e];m+=!H.get(act(sw(a.x,i,j),r));}odd+=m%2;missing+=m;}
 int num=2*(120120-2*n42-3*n322)-3*missing;
 printf("root %d actual remaining 32 rows %d odd layers %d; j0 projected residual %d/2\n",r,missing,odd,num);}
 assert(H.size==120*(int)C.size());printf("verified extended centers %zu distinct te %d\n",C.size(),H.size);
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"grow.cpp"; p.write_text(cpp)
    exe=str(p.with_suffix(""))
    subprocess.run(["g++","-O3","-std=c++17",str(p),"-o",exe],check=True)
    for b,q in enumerate((perm((0,1,2,3,4)),perm((0,1,2,3),(4,5)))):
        C=core(b,q)
        gc.collect()
        if C:
            f=Path(d)/"seed"
            f.write_bytes(b''.join(sum(v<<(4*i) for i,v in enumerate(x)).to_bytes(8,"little")
                                   for x in sorted(C)))
            subprocess.run([exe,str(b),str(f)],check=True,timeout=44)
```
