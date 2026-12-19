```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, json, zlib, base64, time
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

src=r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;using V=vector<int>;using P=vector<V>;
int ct(int x){return __builtin_popcount((unsigned)x);}
V canon(const V&L,P c,const V&tw){
 for(;;){vector<uint64_t>ty;
  for(int e:L){uint64_t t=0;for(auto&a:c){int k=0;for(int u:a)k+=e>>u&1;t=t*16+k;}ty.push_back(t);}
  P q;for(auto&a:c){if(a.size()==1){q.push_back(a);continue;}map<vector<uint64_t>,V> g;
   for(int u:a){vector<uint64_t>s;for(unsigned i=0;i<L.size();i++)if(L[i]>>u&1)s.push_back(ty[i]);
    sort(s.begin(),s.end());g[s].push_back(u);}for(auto&x:g)q.push_back(x.second);}
  if(q.size()==c.size())break;c.swap(q);}
 int t=-1;for(unsigned i=0;i<c.size();i++){bool split=false;
  for(int u:c[i])if(!(tw[c[i][0]]>>u&1))split=true;
  if(split&&(t<0||c[i].size()<c[t].size()))t=i;}
 if(t<0){V ord,out;for(auto&a:c)ord.insert(ord.end(),a.begin(),a.end());
  for(int e:L){int f=0;for(unsigned j=0;j<ord.size();j++)f|=((e>>ord[j])&1)<<j;out.push_back(f);}
  sort(out.begin(),out.end());return out;}
 int used=0;V best;bool first=true;for(int u:c[t])if(!(used>>u&1)){
  used|=tw[u];P p=c;p[t].erase(find(p[t].begin(),p[t].end(),u));p.insert(p.begin()+t,V{u});
  V v=canon(L,p,tw);if(first||v<best)best=v;first=false;}return best;
}
V key(V L,int n,bool marked){
 sort(L.begin(),L.end());P p(1);V tw(n);
 for(int u=0;u<n;u++){if(marked&&u==n-1)p.push_back(V{u});else p[0].push_back(u);tw[u]|=1<<u;
  for(int v=0;v<u;v++){int d=(1<<u)|(1<<v);bool ok=true;
   for(int e:L)if(ct(d&e)==1&&!binary_search(L.begin(),L.end(),d^e)){ok=false;break;}
   if(ok){tw[u]|=1<<v;tw[v]|=1<<u;}}}return canon(L,p,tw);}
V lines(const V&L,int n){V f=L;for(int i=0;i<n;i++)for(int j=0;j<i;j++){
 int s=(1<<i)|(1<<j);bool ok=true;for(int e:L)if((e&s)==s){ok=false;break;}if(ok)f.push_back(s);}return f;}
void gen(const V&f,int j,int used,int n,bool mark,V&tmp,set<V>&out){
 V l;for(int e:tmp)if(ct(e)>2)l.push_back(e);out.insert(key(l,n+1,mark));
 for(int k=j;k<(int)f.size();k++)if(!(f[k]&used)){
  tmp[k]^=1<<n;gen(f,k+1,used|f[k],n,mark,tmp,out);tmp[k]^=1<<n;}}
set<V> extend(const set<V>&db,int n,bool mark){
 set<V>out;for(auto&l:db){auto f=lines(l,n),tmp=f;gen(f,0,0,n,mark,tmp,out);}return out;}
bool mel(const V&f,int n){
 for(int s=7;s<(1<<n);s++){int m=ct(s);if(m<3)continue;int z=0;bool col=false;
  for(int e:f){int k=ct(e&s);if(k==m){col=true;break;}if(k>=2)z+=3-k;}if(!col&&z<3)return false;}return true;}
int main(){set<V>db{V{}};for(int n=2;n<=9;n++){
 if(n>=7)for(auto&l:extend(db,n,true)){
  int o=16-n,p=1<<n;auto f=lines(l,n+1);V d(n);int sec=0;
  for(int e:f)if(!(e&p)){sec++;for(int i=0;i<n;i++)d[i]+=e>>i&1;}
  if(sec<o||*max_element(d.begin(),d.end())>o-2||!mel(f,n+1))continue;
  cout<<n;for(int e:l)cout<<" "<<e;cout<<"\n";}
 if(n<9)db=extend(db,n,false);}}
'''
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","s.cpp","-o","s"],cwd=td,check=True)
    data=subprocess.check_output([str(path/"s")],text=True).splitlines()

D={7:[],8:[],9:[]}
for row in data:
    n,*rich=map(int,row.split())
    p=1<<n
    fl=rich.copy()
    for i,j in combinations(range(n+1),2):
        s=(1<<i)|(1<<j)
        if all(e&s!=s for e in rich): fl.append(s)
    f=tuple(e^p for e in fl if e&p)
    l=tuple(e for e in fl if not e&p)
    inc=tuple(tuple(e.bit_count() for e in l if e>>i&1) for i in range(n))
    fiber=tuple(next(e.bit_count() for e in f if e>>i&1) for i in range(n))
    profile=(tuple(sorted(e.bit_count() for e in f)),tuple(sorted(e.bit_count() for e in l)))
    D[n].append((profile,l,inc,fiber,rich))

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def patterns(sec,cap):
    out=[]
    def visit(start,used,ls,ks):
        if ls:out.append((ls,used,tuple(sorted(ks))))
        for j in range(start,len(sec)):
            e=sec[j]
            if not used&e and (used|e).bit_count()<=cap:
                visit(j+1,used|e,ls+(j,),ks+(e.bit_count(),))
    visit(0,0,(),())
    return out

for a,b in [(7,9),(8,8)]:
    A,B=D[a],D[b]
    cases=[(x,y,h) for x in range(a+1) for y in range(b+1) for h in (0,1) if x+y+h>=3]
    @lru_cache(None)
    def budget(N,M):
        return np.array([(C(x+y+h,2)-3)*C(N,x)*C(M,y) for x,y,h in cases],dtype=np.int64)
    @lru_cache(None)
    def weight(N,M,r,s,g):
        ans=[]
        for x,y,h in cases:
            m=x+y+h
            z=0
            for i in range(min(r,x)+1):
                for j in range(min(s,y)+1):
                    for k in range(min(g,h)+1):
                        t=i+j+k
                        if t<3:continue
                        deficit=C(t,2)+t-3-(m if t==m else 0)
                        z+=deficit*C(r,i)*C(N-r,x-i)*C(s,j)*C(M-s,y-j)*C(g,k)*C(1-g,h-k)
            ans.append(z)
        return np.array(ans,dtype=np.int64)
    @lru_cache(None)
    def contribution(N,M,prof,flip):
        f,l=prof
        def W(r,s,g):
            return weight(N,M,s,r,g) if flip else weight(N,M,r,s,g)
        return sum((c*W(k,0,1) for k,c in Counter(f).items()),start=np.zeros(len(cases),dtype=np.int64))+sum(c*W(k,1,0) for k,c in Counter(l).items())
    U,V=[list(dict.fromkeys(s[0] for s in arr)) for arr in (A,B)]
    ui={u:i for i,u in enumerate(U)}
    vi={v:i for i,v in enumerate(V)}
    F=np.array([contribution(a,b,u,False) for u in U])
    G=np.array([contribution(a,b,v,True) for v in V])
    keep=(np.add.outer([sum(u[1]) for u in U],[sum(v[1]) for v in V])<=a*b)
    for k in range(len(cases)):
        keep &= np.add.outer(F[:,k],G[:,k])<=budget(a,b)[k]
    byprof={}
    for j,s in enumerate(B):byprof.setdefault(vi[s[0]],[]).append(j)
    pairs=[(i,j) for i,t in enumerate(A) for v in np.flatnonzero(keep[ui[t[0]]])
           for j in byprof[v] if a!=b or i<=j]
    print((a,b),"before distinguished-point Melchior",len(pairs),flush=True)

    def options(t,v,flip,full):
        n,o=(b,a) if flip else (a,b)
        N,M=(a,b-1) if flip else (a-1,b)
        def W(r,s,g):
            return weight(N,M,s,r,g) if flip else weight(N,M,r,s,g)
        # Exclude a fixed point of this color; all lines on it must have
        # their population reduced by one. Complementary sums give the
        # bound for restrictions required to include the point as well.
        base=budget(N,M)-contribution(N,M,t[0],flip)-contribution(N,M,v[0],not flip)
        out=[]
        for inc,f in zip(t[2],t[3]):
            slack=base+W(f,0,1)-W(f-1,0,1)
            for k in inc:slack=slack+W(k,1,0)-W(k-1,1,0)
            good={}
            op=[]
            for ls,used,ks in patterns(v[1],o-len(inc)):
                if ks not in good:
                    z=slack.copy()
                    for k in ks:z+=W(1,k,0)-W(0,k,0)
                    good[ks]=np.all(z>=0) and np.all(z<=full)
                if good[ks]:op.append((ls,used))
            if not op:return None
            out.append(op)
        return out

    def packing(red,blue,t,v):
        pool=IDPool()
        cells=[[pool.id() for j in range(b)] for i in range(a)]
        clauses=[]
        def one(ids):
            if len(ids)<=4:
                clauses.append(ids)
                clauses.extend([-x,-y] for x,y in combinations(ids,2))
            else:
                clauses.extend(CardEnc.equals(ids,1,vpool=pool,encoding=EncType.seqcounter).clauses)
        for flip,side,other in [(False,red,v),(True,blue,t)]:
            required=[[] for _ in other[1]]
            for i,op in enumerate(side):
                ids=[]
                for ls,used in op:
                    q=pool.id();ids.append(q)
                    for k in ls:required[k].append(q)
                    while used:
                        bit=used&-used;used-=bit;j=bit.bit_length()-1
                        clauses.append([-q,-cells[j][i] if flip else cells[i][j]])
                one(ids)
            for rr in required:
                if not rr:return False
                one(rr)
        with Solver(name="g4",bootstrap_with=clauses) as sol:
            sol.conf_budget(18000)
            return sol.solve_limited()
    counts=Counter()
    left=[]
    for i,j in pairs:
        t,v=A[i],B[j]
        full=budget(a,b)-F[ui[t[0]]]-G[vi[v[0]]]
        rr=options(t,v,False,full)
        if rr is None:continue
        bb=options(v,t,True,full)
        if bb is None:continue
        counts["locally_possible"]+=1
        z=packing(rr,bb,t,v)
        counts[str(z)]+=1
        if z is not False:left.append((t[4],v[4],int(z is True)))
    print((a,b),"locally possible and exact-cover SAT status",dict(counts),flush=True)
    if left:
        uniq=[];index={}
        def ix(l):
            l=tuple(l)
            if l not in index:index[l]=len(uniq);uniq.append(l)
            return index[l]
        encoded=[(ix(u),ix(v),z) for u,v,z in left]
        print("remaining rich-line masks (p last), indexed pairs, 1=SAT/0=unresolved:",
              base64.b64encode(zlib.compress(json.dumps([uniq,encoded],separators=(',',':')).encode(),9)).decode(),flush=True)
    patterns.cache_clear()
```
