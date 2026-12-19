```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

start=time.monotonic()
target={150,519,524,685,687,690,692,1070,1163,1165,1554,1722,1725,1888,1890,1893,1895,2058,2060,2063}
E=255
def sub(x,y):return x&y==x
def mask(s):return sum(1<<(int(i)-1) for i in s)
def name(x):return ''.join(str(i+1) for i in range(8) if x>>i&1)
lines={mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
rk=[x.bit_count()-3+min((E^x).bit_count(),2 if E^x in lines else 3) for x in range(256)]
cl=[sum(1<<i for i in range(8) if rk[x|1<<i]==rk[x]) for x in range(256)]
fl=[x for x in range(256) if cl[x]==x]
L,R,H=([f for f in fl if rk[f]==k] for k in (2,3,4))
@lru_cache(None)
def mid(p,b):return tuple(f for f in fl if f!=p and f!=b and sub(p,f) and sub(f,b))
aut=[]
for u,v,w in permutations(range(1,8),3):
    if u^v==w:continue
    img=(u,v,u^v,w,u^w,v^w,u^v^w,8)
    aut.append(tuple(sum(1<<(img[i]-1) for i in range(8) if f>>i&1) for f in range(256)))
def anchors(rs):
    for f in fl:
        xs=tuple(f&r for r in rs);js=[cl[f|r] for r in rs]
        if max(map(rk.__getitem__,xs))<=2 and all(u&v==f for u,v in combinations(js,2)):yield f,xs
cc=[];seen=set();ac={}
for rs in combinations(R,3):
    if rs in seen or any(cl[u|v]!=E for u,v in combinations(rs,2)):continue
    seen.update(tuple(sorted(g[r] for r in rs)) for g in aut)
    aa=list(anchors(rs))
    if any(rk[x]!=2 for _,xs in aa for x in xs):continue
    ac[rs]=aa
    stab=[g for g in aut if {g[r] for r in rs}==set(rs)]
    for hs in [(3,3,3)]+sorted(set(permutations((3,3,4)))):
        def tr(g):return tuple(hs[rs.index(g[r])] for r in rs)
        if hs!=min(map(tr,stab)):continue
        s=[g for g in stab if tr(g)==hs]
        for t in H:
            if t==min(g[t] for g in s):cc.append((rs,hs,t))
assert len(cc)==2196 and all(sum(cc[i][1])==9 for i in target)
intervals=[(p,b) for p in fl for b in fl if p!=b and sub(p,b)]
iv={};N=256
for p,b in intervals:
    if rk[p]<2:iv[p,b]=b
    else:iv[p,b]=N;N+=1
rows=set()
def row(terms,rhs=0):
    c=Counter()
    for j,k in terms:
        if j>=256 or rk[j]>=2:c[j]+=k
    cs=tuple(sorted((j,k) for j,k in c.items() if k))
    if cs:rows.add((cs,rhs))
    else:assert rhs<=0
for p,b in intervals:
    pb=iv[p,b]
    if rk[p]>=2:
        for s in (-1,1):row([(pb,s),(p,s),(b,-s)])
    for f in mid(p,b):
        for s in (-1,1):row([(pb,s),(iv[p,f],-s),(iv[f,b],-s)])
    m=[f for f in mid(p,b) if rk[f]>=2]
    def packs(i,used,sel,join):
        for j in range(i,len(m)):
            f=m[j];delta=f^p
            if used&delta:continue
            u=join|f;ss=sel+(f,)
            if len(ss)>=2 and cl[u]==b:
                row([(pb,1)]+[(iv[p,g],-1) for g in ss])
                if rk[p]>=2:row([(b,1),(p,len(ss)-1)]+[(g,-1) for g in ss])
            packs(j+1,used|delta,ss,u)
    packs(0,0,(),p)
    for f,g,h in combinations(m,3):
        if f&g&h!=p or f&g==p or f&h==p or g&h==p or cl[f|g|h]!=b:continue
        if any(sub(x,y) or sub(y,x) for x,y in ((f,g),(f,h),(g,h))):continue
        row([(pb,2),(iv[p,f],-1),(iv[p,g],-1),(iv[p,h],-1)])
        for x,y,z in ((f,g,h),(f,h,g),(g,h,f)):row([(iv[x,b],1),(iv[y,b],1),(iv[p,z],-1)])
for f,g in combinations(fl,2):
    if sub(f,g) or sub(g,f):continue
    b=cl[f|g];p=f&g
    row([(iv[f,b],1),(iv[p,g],-1)])
    row([(iv[g,b],1),(iv[p,f],-1)])
for rs,aa in ac.items():
    for f,xs in aa:row([(iv[f,E],1)]+[(iv[x,r],-1) for x,r in zip(xs,rs)])
@lru_cache(None)
def step(flag):
    out=[];ch=(0,)+flag+(E,)
    for i,(p,b) in enumerate(zip(ch,ch[1:])):
        bit=(b^p)&-(b^p)
        for f in mid(p,b):out.append((flag[:i]+(f,)+flag[i:],b if f&bit else p,f))
    return out
cuts=set();seen=set()
for ls in combinations(L,3):
    if ls in seen:continue
    seen.update(tuple(sorted(g[l] for l in ls)) for g in aut)
    c={():1}
    for l in ls:
        d=Counter()
        for flag,m in c.items():
            for nf,p,f in step(flag):d[nf]+=m*(int(sub(l,p))-int(sub(l,f)))
        c={k:v for k,v in d.items() if v}
    d=Counter()
    for flag,m in c.items():
        for _,p,f in step(flag):d[p]+=m;d[f]-=m
    d={f:v for f,v in d.items() if rk[f]>=2 and v}
    if not d:continue
    assert d[E]==1 and all(v==-1 for f,v in d.items() if f!=E)
    cuts.update(tuple(sorted(g[f] for f in d if f!=E)) for g in aut)
assert len(cuts)==952
for ss in cuts:
    row([(E,1)]+[(f,-1) for f in ss],1)
    for f in ss:row([(iv[f,E],1)]+[(g,-1) for g in ss if g!=f],1)

Q=Counter()
def bit(f,i):return 8*f+i
def term(s,v):
    if not v:return
    k=0
    for b in sorted(s,key=lambda b:(rk[b>>3],b),reverse=True):k=(k<<11)+b
    Q[k]+=v
def triangle(pre,c,ws,v):
    term((pre,),v*c*(c-1)//2)
    for j,(f,w) in enumerate(ws):
        for i in range(1,7):
            a=bit(f,i)
            term((pre,a),v*(w*c+w*w*(i-1)+w*(w-1)//2))
            for g,t in ws[:j]:
                for k in range(1,7):term((pre,a,bit(g,k)),v*w*t)
term((),35)
for t in H:
    for i in range(4,7):term((bit(t,i),),-comb(i-1,3))
for r in R:
    s=[t for t in H if sub(r,t)]
    for i in range(3,7):
        a=bit(r,i);v=comb(i-1,2)
        term((a,),v*(-7+i*(1-len(s))))
        for t in s:
            for k in range(1,7):term((a,bit(t,k)),v)
for f in L:
    rr=[r for r in R if sub(f,r)]
    for i in range(2,7):
        a=bit(f,i);v=1-i
        triangle(a,-6+i*(1-len(rr)),[(r,1) for r in rr],v)
        for t in H:
            if sub(f,t):
                s=[r for r in rr if sub(r,t)]
                triangle(a,i*(len(s)-1),[(t,1)]+[(r,-1) for r in s],-v)
Q={k:v for k,v in Q.items() if v}
assert len(Q)==132371

cpp=r'''
#include <bits/stdc++.h>
using namespace std;
using K=uint64_t;
using Poly=vector<pair<K,int>>;
struct Row{vector<pair<int,int>> c;int b;};
struct Box{vector<int> l,u;};
vector<Row> rr;vector<vector<int>> tt,act;
int N,nodes,neg,pending,limit,stamp; vector<int> queued;
long long rootlb; vector<int> neglo,neghi;
bool prop(Box &x,const vector<vector<int>>&touch,const vector<int>&fs,bool all=false){
 ++stamp;deque<int> q;
 auto push=[&](int j){if(queued[j]!=stamp){queued[j]=stamp;q.push_back(j);}};
 if(all)for(int j=0;j<(int)rr.size();j++)push(j);else for(int f:fs)for(int j:touch[f])push(j);
 while(!q.empty()){
  int j=q.front();q.pop_front();queued[j]=0;auto &r=rr[j];int s=-r.b;
  for(auto [f,w]:r.c)s+=w*(w>0?x.u[f]:x.l[f]);
  if(s<0)return false;
  for(auto [f,v]:r.c){
   if(v>0){int k=x.u[f]-s/v;if(k<=x.l[f])continue;x.l[f]=k;}
   else{int k=x.l[f]+s/(-v);if(k>=x.u[f])continue;x.u[f]=k;}
   for(int a:touch[f])push(a);
  }
 }
 return true;
}
// Partition by first height. Within each part enumerate the possible
// height, then relax the remaining parts independently. This gives
// min(sum P_f) >= sum min(P_f); its bottom, linear layer is exact.
long long gated(const Poly &p){
 bool linear=true;for(auto [k,v]:p)if(k>=2048){linear=false;break;}
 long long out=0;
 if(linear){
  int sum[256][8]={};bool used[256]={};vector<int> fs;
  for(auto [k,v]:p)if(k){
   int f=k>>3;if(!used[f]){used[f]=true;fs.push_back(f);}sum[f][k%8]+=v;
  }else out+=v;
  for(int f:fs){int s=0,m=0;for(int i=1;i<=6;i++){s+=sum[f][i];m=min(m,s);}out+=m;}
 }else{
  map<int,array<Poly,7>> groups;
  for(auto [k,v]:p)if(k){
   int a=k&2047;groups[a>>3][a%8].emplace_back(k>>11,v);
  }else out+=v;
  for(auto &[f,ls]:groups){long long m=0;Poly acc;
   for(int i=1;i<=6;i++)if(!ls[i].empty()){
    acc.insert(acc.end(),ls[i].begin(),ls[i].end());m=min(m,gated(acc));
   }out+=m;
  }
 }
 return out;
}
void dfs(const Box &x,const Poly &P,int dep){
 if(nodes>=limit){pending++;return;}nodes++;
 unordered_map<K,int> co;
 for(auto [key,v]:P){
  K k1=0;int shift=0;bool ok=true;
  for(K k=key;k;k>>=11){int b=k&2047,f=b>>3,i=b%8;
   if(x.u[f]<i){ok=false;break;}if(x.l[f]<i){k1|=K(b)<<shift;shift+=11;}
  }if(ok)co[k1]+=v;
 }
 int wt[2048]={};Poly red;red.reserve(co.size());
 for(auto [key,v]:co)if(v){
  red.emplace_back(key,v);
  for(K k=key;k;k>>=11)wt[k&2047]+=abs(v);
 }
 long long lb=gated(red);if(!dep)rootlb=lb;if(lb>=0)return;
 int split=0;long long best=0;
 for(int f=0;f<255;f++)for(int i=x.l[f]+1;i<=x.u[f];i++){
  long long w=(long long)wt[8*f+i]*(1+min(i-x.l[f]-1,x.u[f]-i));
  if(w>best){best=w;split=8*f+i;}
 }
 if(!split){if(!neg){neglo=x.l;neghi=x.u;}neg++;return;}
 int f=split>>3,i=split%8;Box y=x;y.l[f]=i;
 if(prop(y,act,{f}))dfs(y,red,dep+1);
 y=x;y.u[f]=i-1;if(prop(y,act,{f}))dfs(y,red,dep+1);
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int nr,np,nc;cin>>N>>nr>>np>>nc>>limit;
 rr.resize(nr);queued.resize(nr);tt.resize(N);
 for(int j=0;j<nr;j++){int k;cin>>k>>rr[j].b;while(k--){int f,v;cin>>f>>v;rr[j].c.push_back({f,v});tt[f].push_back(j);}}
 Poly P(np);for(auto &[k,v]:P)cin>>k>>v;
 Box base;base.l.assign(N,0);base.u.assign(N,8);for(int i=0;i<256;i++)cin>>base.u[i];base.l[255]=8;
 if(!prop(base,tt,{},true))return 2;
 for(int c=0;c<nc;c++){
  Box x=base;int id,k;cin>>id>>k;vector<int> fs;bool ok=true;
  while(k--){int f,l,u;cin>>f>>l>>u;x.l[f]=max(x.l[f],l);x.u[f]=min(x.u[f],u);fs.push_back(f);if(x.u[f]<x.l[f])ok=false;}
  nodes=neg=pending=0;rootlb=999999;
  if(ok&&prop(x,tt,fs)){
   act.assign(N,{});
   for(int j=0;j<nr;j++){int m=-rr[j].b;for(auto [f,w]:rr[j].c)m+=w*(w>0?x.l[f]:x.u[f]);if(m<0)for(auto [f,w]:rr[j].c)act[f].push_back(j);}
   dfs(x,P,0);
  }
  cout<<id<<" "<<nodes<<" "<<rootlb<<" "<<neg<<" "<<pending<<endl;
  if(neg){cout<<"BOX "<<id;for(int f=0;f<256;f++)if(neghi[f])cout<<" "<<f<<":"<<neglo[f]<<":"<<neghi[f];cout<<endl;}
 }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/'search.cpp';p.write_text(cpp);exe=Path(d)/'search'
    subprocess.run(['g++','-std=c++17','-O3',str(p),'-o',str(exe)],check=True)
    data=[f"{N} {len(rows)} {len(Q)} {len(target)} 25000"]
    for cs,b in sorted(rows):data.append(' '.join(map(str,[len(cs),b]+[j for pair in cs for j in pair])))
    data.extend(f'{k} {v}' for k,v in Q.items())
    data.append(' '.join(str(8 if f==E else 6 if f in L+R+H else 0) for f in range(256)))
    for i in sorted(target):
        rs,hs,t=cc[i]
        spec=[(t,6,6)]+[(r,z,z) for r,z in zip(rs,hs)]+[(x,sum(hs)-8,6) for _,xs in ac[rs] for x in xs]
        data.append(' '.join(map(str,[i,len(spec)]+[v for item in spec for v in item])))
    inp=Path(d)/'data';inp.write_text('\n'.join(data))
    print("prepared",len(rows),"rows; id nodes root-Q-bound negative-boxes pending",flush=True)
    with inp.open() as stream:
        with subprocess.Popen([str(exe)],stdin=stream,stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                s=line.rstrip()
                if s.startswith('BOX'):print(s,flush=True)
                else:
                    i=int(s.split()[0]);rs,hs,t=cc[i]
                    print(s,tuple(map(name,rs)),name(t),round(time.monotonic()-start,1),flush=True)
            assert proc.wait()==0
```
