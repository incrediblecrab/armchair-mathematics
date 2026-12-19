```python
from pathlib import Path
import tempfile, zlib, base64, hashlib, time

# Print the reusable kernel because the execution directory resets between turns.
kit = r'''
from collections import Counter, defaultdict
from functools import cache
from itertools import product, combinations
from math import factorial, prod
from pathlib import Path
import ctypes as C, subprocess, shutil, tempfile
import networkx as nx
profiles=[(0,p,12-p,l,h) for p in (4,5,6) for l in range(3,p)
          for h in range(12-p+l,12)]+[(1,5,6,2,12)]
totals=[105,357,242,242,384,468,316,468,316,316,12514]
survive=[77,318,229,228,339,448,303,398,303,257,9932]
@cache
def catalog(mark):
    cat=defaultdict(set)
    for n in ([13] if mark else range(1,13)):
        for g in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
            cen=nx.center(g)
            bi=nx.algorithms.bipartite.color(g)
            for flip in range(2):
                c={v:bi[v]^flip for v in g}
                a=sum(x==0 for x in c.values())
                b=n-a
                if mark and (a,b)!=(6,7) or not mark and (a>6 or b>8):continue
                def rec(u,parent):
                    return c[u],tuple(sorted(rec(v,u) for v in g[u] if v!=parent))
                def put():cat[a,b].add(min(rec(v,None) for v in cen))
                if not mark:put();continue
                for i,j in product([v for v in g if not c[v]],[v for v in g if c[v]]):
                    if j not in g[i]:
                        c[i],c[j]=2,3
                        put()
                        c[i],c[j]=0,1
    return cat
@cache
def fs(a,b,k):
    if not k:return ((),) if (a,b)==(0,0) else ()
    out=set()
    for (i,j),ts in catalog(False).items():
        if i<=a and j<=b and a+b-i-j>=k-1:
            for rem in fs(a-i,b-j,k-1):
                out.update((t,)+rem for t in ts if not rem or t<=rem[0])
    return tuple(sorted(out))
@cache
def aut(t):
    return prod(aut(k)**m*factorial(m) for k,m in Counter(t[1]).items())
@cache
def rows(r,p,q,h):
    ans=[]
    for f in (((t,) for t in sorted(catalog(True)[6,7])) if r else fs(p,q,12-h)):
        ids=[iter(range(p)),iter(range(p,p+q)),iter([11]),iter([11])]
        row=[0]*12
        def rec(t):
            c,ch=t
            u=next(ids[c])
            for tt in ch:
                v=rec(tt)
                i,j=(u,v) if c&1 else (v,u)
                assert i!=j
                row[i]|=1<<j
            return u
        for t in f:rec(t)
        st=prod(aut(t)**m*factorial(m) for t,m in Counter(f).items())
        wt,rem=divmod(factorial(p)*factorial(q),st)
        assert not rem and sum(x.bit_count() for x in row)==h
        ans.append((row,wt))
    return ans
src=r"""
#include <algorithm>
#include <cassert>
#include <cstring>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using L=vector<int>;
const int F=4095,N=34;
int ct(int x){return __builtin_popcount((unsigned)x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
struct Flow{
 int hd[N],lev[N],it[N],bal[N]{},to[512],cp[512],nx[512],ne=0;
 Flow(){fill(hd,hd+N,-1);}
 void add(int u,int v,int c){
  assert(ne+2<=512 && c>=0);
  to[ne]=v;cp[ne]=c;nx[ne]=hd[u];hd[u]=ne++;
  to[ne]=u;cp[ne]=0;nx[ne]=hd[v];hd[v]=ne++;
 }
 void bd(int u,int v,int lo,int hi){
  assert(lo<=hi);bal[u]-=lo;bal[v]+=lo;if(hi>lo)add(u,v,hi-lo);
 }
 int push(int u,int f){
  if(u==33)return f;
  for(int &e=it[u];e>=0;e=nx[e])if(cp[e]&&lev[to[e]]==lev[u]+1){
   int d=push(to[e],min(f,cp[e]));if(d){cp[e]-=d;cp[e^1]+=d;return d;}
  }return 0;
 }
 bool ok(){
  int need=0;
  for(int i=0;i<32;i++)if(bal[i]>0){add(32,i,bal[i]);need+=bal[i];}
   else if(bal[i]<0)add(i,33,-bal[i]);
  while(need){
   fill(lev,lev+N,-1);int qu[N]={32},n=1;lev[32]=0;
   for(int i=0;i<n;i++)for(int e=hd[qu[i]];e>=0;e=nx[e])
    if(cp[e]&&lev[to[e]]<0){lev[to[e]]=1+lev[qu[i]];qu[n++]=to[e];}
   if(lev[33]<0)return false;copy(hd,hd+N,it);
   while(need){int d=push(32,need);if(!d)break;need-=d;}
  }return true;
 }
};
int p,q,l,P,Q,R,ho[12],hi_[12],fr[12],A[12],B[12],px[4096],qy[4096];
int uni[4096],dup_[4096],ma[4096],mb[4096],ends[13][2],h;
L ys[4096],dom[13],adj[24],best;
unordered_map<string,bool> memo;
extern "C" void init(int pp,int qq,int ll){
 p=pp;q=qq;l=ll;P=(1<<p)-1;Q=((1<<q)-1)<<p;R=F^P^Q;memo.clear();
 for(int x=0;x<=F;x++){
  px[x]=ct(x&P);qy[x]=ct(x&Q);ys[x].clear();
  if(ct(x)<2||ct(x)>8)continue;
  int rest=F^x;
  for(int a=rest;a;a&=a-1)for(int b=a&(a-1);b;b&=b-1)
   ys[x].push_back(rest^(a&-a)^(b&-b));
 }
}
bool exact(int u,int v,int x,int y){
 int S=F^x^y,ex=x^(1<<u),ey=y^(1<<v),in[12]{},out[12]{},j=0;
 for(int z=S;z;z&=z-1,++j){
  int i=ix(z);if(!(hi_[i]&ex))in[i]=28+j;if(!(ho[i]&ey))out[i]=30+j;
 }
 string key(12,' ');
 for(int i=0;i<12;i++){
  int b=1<<i,role=x&b?(i==u?1:0):y&b?(i==v?3:2):
   4+int(bool(in[i]))+2*int(bool(out[i]));
  key[i]=8*(A[i]+5*B[i])+role;
 }
 sort(key.begin(),key.begin()+p);sort(key.begin()+p,key.begin()+p+q);
 auto it=memo.find(key);if(it!=memo.end())return it->second;
 Flow f;
 for(int z=S;z;z&=z-1){
  int i=ix(z);if(in[i])f.bd(in[i],16+i,1,11);if(out[i])f.bd(4+i,out[i],1,11);
 }
 f.bd(1,0,3*p+3*q-l,3*p+3*q-l);f.bd(0,2,3*q-l,3*q-l);f.bd(3,1,3*p-l,3*p-l);
 for(int a=0;a<12;a++){
  int b=1<<a;
  if(b&P)f.bd(0,4+a,3,3);else f.bd(2,4+a,B[a],q);
  if(b&Q)f.bd(16+a,1,3,3);else f.bd(16+a,3,A[a],p);
  int allowed=fr[a]&((b&x)?F^y:F);
  for(int z=allowed;z;z&=z-1){
   int v=ix(z);f.add(out[a]&&((1<<v)&ey)?out[a]:4+a,
                      in[v]&&(b&ex)?in[v]:16+v,1);
  }
 }
 bool ans=f.ok();if(memo.size()>700000)memo.clear();memo.emplace(key,ans);return ans;
}
int side(int xy,int n){return n<12?xy>>12:xy&F;}
L minimal(L vals){
 sort(vals.begin(),vals.end(),[](int a,int b){return ct(a)!=ct(b)?ct(a)<ct(b):a<b;});
 vals.erase(unique(vals.begin(),vals.end()),vals.end());L out;
 for(int a:vals){
  bool add=true;for(int b:out)if((a&b)==b){add=false;break;}
  if(add)out.push_back(a);
 }return out;
}
L wings[24][13];
L join(const L&a,const L&b){
 L t;bool seen[4096]{};
 for(int x:a)for(int y:b)if(!(x&y)&&!seen[x|y]){seen[x|y]=true;t.push_back(x|y);}
 return minimal(move(t));
}
bool pack(int n,L es){
 sort(es.begin(),es.end(),[&](int a,int b){return wings[n][a].size()<wings[n][b].size();});
 L t{0};for(int e:es){t=join(t,wings[n][e]);if(t.empty())return false;}return true;
}
bool visited[24];
L tree(int n,int pare){
 visited[n]=true;
 vector<L> ds;
 for(int e:adj[n])if(e!=pare){
  int v=ends[e][0]^ends[e][1]^n;L child=tree(v,e),allowed;
  for(int xy:dom[e]){
   int their=side(xy,v);
   for(int z:child)if(!(z&their)){allowed.push_back(side(xy,n));break;}
  }
  ds.push_back(minimal(move(allowed)));
 }
 sort(ds.begin(),ds.end(),[](const L&a,const L&b){return a.size()<b.size();});
 L t{0};for(auto &d:ds){t=join(t,d);if(t.empty())break;}return t;
}
extern "C" int classify(int *row,int *info){
 memcpy(ho,row,sizeof(ho));fill(hi_,hi_+12,0);
 int eno[12][12],mi[12]{},mo[12]{};h=0;best.clear();
 for(auto &d:dom)d.clear();for(auto &d:adj)d.clear();
 for(int a=0;a<12;a++){
  fr[a]=((P&(1<<a))?F:Q)&~(1<<a);mo[a]=fr[a]|ho[a];
  for(int z=ho[a];z;z&=z-1){int v=ix(z);hi_[v]|=1<<a;eno[a][v]=h;
   adj[v].push_back(h);adj[a+12].push_back(h);ends[h][0]=v;ends[h++][1]=a+12;}
  for(int z=mo[a];z;z&=z-1)mi[ix(z)]|=1<<a;
 }
 int sa=3*p-l,sb=3*q-l;
 for(int i=0;i<12;i++){
  int b=1<<i;B[i]=(b&P)?0:max(0,4-ct(ho[i]));A[i]=(b&Q)?0:max(0,4-ct(hi_[i]));
  sa-=A[i];sb-=B[i];
 }
 if(sa>=0 && sb>=0){
  for(int z=1;z<=F;z++){
   int i=ix(z),a=z&(z-1),b=z&-z;
   uni[z]=uni[a]|ho[i];dup_[z]=dup_[a]|(uni[a]&ho[i]);
   mb[z]=max(mb[a],B[i]+int(bool(Q&b)));ma[z]=max(ma[a],A[i]+int(bool(P&b)));
  }
  for(int x=1;x<F;x++){
   int dest=uni[x]&~x;if(!dest||ct(dest)>3)continue;
   for(int y:ys[x]){
    int bh=dest&y;if(!bh||(bh&(bh-1))||(dup_[x]&bh))continue;
    if(mb[x]>q-qy[y]||ma[y]>p-px[x])continue;
    int lx=px[x]*max(0,4-p-ct(R)+ct(y&(P|R)));
    int ly=qy[y]*max(0,4-q-ct(R)+ct(x&(Q|R)));
    if(lx+ly>l)continue;
    int v=ix(bh),ut=hi_[v]&x,u=ix(ut);bool ok=true;
    for(int z=F^x^y;z;z&=z-1){
     int i=ix(z);if(!(mi[i]&(x^ut))||!(mo[i]&(y^bh))){ok=false;break;}
    }
    if(!ok)continue;
    int ax=sa,by=sb;
    for(int z=(P|R)&~y;z;z&=z-1)ax+=min(A[ix(z)],px[x]-int(bool((z&-z)&x&P)));
    for(int z=(Q|R)&~x;z;z&=z-1)by+=min(B[ix(z)],qy[y]-int(bool((z&-z)&y&Q)));
    if(max(lx,3*px[x]-ax)+max(ly,3*qy[y]-by)>l)continue;
    if(exact(u,v,x,y))dom[eno[u][v]].push_back((x<<12)|y);
   }
  }
 }
 for(int e=0;e<h;e++)if(dom[e].empty()){info[0]=e;return 0;}
 int bestn=-1,bestcost=1000000000;
 for(int n=0;n<24;n++)if(adj[n].size()>=2){
  L es=adj[n];
  for(int e:es){L t;for(int xy:dom[e])t.push_back(side(xy,n));wings[n][e]=minimal(move(t));}
  if(pack(n,es))continue;
  sort(es.begin(),es.end(),[](int a,int b){return dom[a].size()>dom[b].size();});
  for(int e:adj[n]){
   L tr=es;tr.erase(find(tr.begin(),tr.end(),e));
   if(!pack(n,tr))es=move(tr);
  }
  int cost=0;for(int e:es)cost+=dom[e].size();
  if(cost<bestcost){best=es;bestn=n;bestcost=cost;}
 }
 if(bestn>=0){
  info[0]=bestn;info[1]=0;for(int e:best)info[1]|=1<<e;
  info[2]=bestcost;return 1;
 }
 fill(visited,visited+24,false);
 for(int i=0;i<24;i++)if(!visited[i]&&!adj[i].empty()&&tree(i,-1).empty()){
  info[0]=i;return 2;
 }
 return 3;
}
extern "C" int getdom(int e,int *out){
 copy(dom[e].begin(),dom[e].end(),out);return dom[e].size();
}
"""
td=tempfile.TemporaryDirectory(prefix="cut312-",dir=".")
root=Path(td.name).resolve()
(root/"d.cpp").write_text(src)
subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-shared","-fPIC",
                str(root/"d.cpp"),"-o",str(root/"d.so")],check=True)
lib=C.CDLL(str(root/"d.so"))
ip=C.POINTER(C.c_int)
lib.init.argtypes=[C.c_int]*3
lib.classify.argtypes=[ip,ip]
lib.getdom.argtypes=[C.c_int,ip]
I12=C.c_int*12
info=I12()
buf=(C.c_int*68000)()
def domain(e):
    m=lib.getdom(e,buf)
    return buf[:m]
'''
packed=base64.b85encode(zlib.compress(kit.encode(),9)).decode()
print("KIT",len(packed),packed,flush=True)
exec(kit)
manifest=hashlib.sha256()
ts=time.monotonic()
for pi,(r,p,q,l,h) in enumerate(profiles):
    lib.init(p,q,l)
    arr=rows(r,p,q,h)
    count=[0]*4
    weights=[0]*4
    starcost=[]
    harder=[]
    for i,(row,wt) in enumerate(arr):
        result=lib.classify(I12(*row),info)
        count[result]+=1
        weights[result]+=wt
        cert=(info[0],info[1]) if result==1 else ((info[0],) if result!=3 else ())
        manifest.update(f"{pi}:{i}:{result}:{cert}\n".encode())
        if result==1:starcost.append(info[2])
        if result>=2:harder.append((i,result))
    assert len(arr)==totals[pi] and count[0]==totals[pi]-survive[pi]
    print("PROFILE",pi,(r,p,q,l,h),"empty/star/tree/joint",count,"labeled",weights,
          "star_core_cut_count(sum,max)",(sum(starcost),max(starcost,default=0)),
          "joint_indices",[i for i,t in harder if t==3],
          "manifest",manifest.hexdigest(),"elapsed",round(time.monotonic()-ts,2),flush=True)
```
