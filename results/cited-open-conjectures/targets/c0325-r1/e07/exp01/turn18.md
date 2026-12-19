```python
from math import comb
from functools import lru_cache
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import tempfile, subprocess, base64, zlib, struct, time

enc="""c-kG&K}cJ790&0CG&M#yM8<XyHri3POY#G0Sq}|N+soKtWkMAy2|JlfHV-Dm%ML3nmpU)=;H8HdIv9nyDJT>LT~+k57E>4#s;ANIvcnuJD-G=94j;b1y!Xp{|K$62GM5?UT2kr0mQ*>WL(a83%w=x6chkLbIWBL>TXIrP%91SopT~5_WlFwRN``w%NxQF{-0dnS7rM*Ib;hVr<tfL!q(d%K_Rg~JmVLLJ%(G5p%SqOA9&kvzuj(09&zP3eaz@U`ns?QbQ>M%n&aMsj)RI}2v$bTjuWqMqr*5Zir*5Zir*5Zir*5Zdr|DkPy{3Cj?{E3s^10>AE$3}HZ_9aG&fBuna?X~st=e0)x9WLo<~8%0dB?nC-m$x9-ZSr+ADbVWpU5Zjg?u49vLoM0D^$DB%k%Q0yeRYO-L8Ck%9Odn*|lX>IN%X&j(JXpTqd91W{%;Wd^$~y2D3DoXMshQSZ9-=Y(Blr6-HR5*qcwsm|(OopKh~Dn<Gy83hA3&1!pa!zw;-5aY}c0A?;_7*SWwu6uHg^j4?%pD&O%v%lya+TkLbd&phIgHcvU`AD;7)4!KMrE%6BrKIaQ=bB8$&&K3Me-pyxBGeeCAvwTUDubAg+7FgsPmRMt*4K^9f7ScBu;$4DET;>YzGs3srXPFHivd=Syd+l<SA|LWGV~jJw*4a+3kY;u89z{kN<p$$S(qM%LY_ZJ_yByNySB^O5tkYt@XK|1FY%utW<kJEF(Lkg>rJ?)Keds=PAG#0Shwel7q5IH%=st8Gx)0rl?nC#X`_O&pK6D=X4n2pCL%*Th&}-;4bQ<~#-9@@}F4A50Ip7yg_>DjKn}2z=C(_p#W||reW@$3d0*frM&L%_I&{yaybQQV^T{$BgJY=6|6np&^Cio#2`Uriv&IqI2V4O)BY_m(7BTl&2?;UJ#$^Uzmj|Tn&()lI("""
pairs=list(struct.iter_unpack('<HH',zlib.decompress(base64.b85decode(enc))))
@lru_cache(None)
def hist(ws,t):
    if not ws:return ((),) if t==0 else ()
    w=ws[-1]
    return tuple(v+(i,) for i in range(t//w+1) for v in hist(ws[:-1],t-i*w))
def profiles(n,m):
    return [p+(0,)+q for p in hist(tuple(range(1,n+1)),n)
            for q in hist(tuple(comb(k,2) for k in range(2,n+1)),
                          comb(n,2)-sum(comb(k,2)*c for k,c in enumerate(p,1)))
            if sum(q)>=m]
P={8:profiles(8,10),10:profiles(10,8)}
gen=r'''
#include <algorithm>
#include <vector>
#include <cstdio>
#include <cstdint>
#include <unordered_map>
using namespace std;using V=vector<int>;using U=uint64_t;
int pc(int s){return __builtin_popcount(s);}int lo(int s){return __builtin_ctz(s);}
U mix(U a){a^=a>>30;a*=0xbf58476d1ce4e5b9ull;a^=a>>27;a*=0x94d049bb133111ebull;return a^(a>>31);}
V G;int n;
struct S{V L;int cl[10][10]{};U c[10]{},key=0;
 S(V ls):L(move(ls)){
 for(int l:G)for(int a=l;a;a&=a-1){c[lo(a)]=pc(l);for(int b=l;b;b&=b-1)cl[lo(a)][lo(b)]=-pc(l);}
 for(int l:L)for(int a=l;a;a&=a-1)for(int b=l;b;b&=b-1)cl[lo(a)][lo(b)]=l;
 for(int k=0;k<3;k++){U d[10]{};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){int l=cl[i][j];d[i]+=mix(c[j]+mix(100+(l>0?pc(l):l)));}
 for(int i=0;i<n;i++)c[i]=mix(c[i])+mix(d[i]);}
 for(int i=0;i<n;i++)key+=mix(c[i]);}
 bool iso(const S&o)const{
 int dom[10]{},ix[10],f[10];
 for(int i=0;i<n;i++){ix[i]=i;for(int j=0;j<n;j++)if(c[i]==o.c[j])dom[i]|=1<<j;if(!dom[i])return false;}
 sort(ix,ix+n,[&](int a,int b){return pc(dom[a])<pc(dom[b]);});
 auto dfs=[&](auto&&self,int k,int used)->bool{if(k==n)return true;int x=ix[k];
 for(int a=dom[x]&~used;a;a&=a-1){int y=lo(a);bool ok=true;
 for(int j=0;j<k&&ok;j++){int u=ix[j],v=f[u],l=cl[x][u],r=o.cl[y][v];
 if(l<=0||r<=0){ok=l==r;continue;}if(pc(l)!=pc(r)){ok=false;break;}
 for(int h=0;h<j;h++)if(((l>>ix[h])&1)!=((r>>f[ix[h]])&1)){ok=false;break;}}
 if(ok){f[x]=y;if(self(self,k+1,used|(1<<y)))return true;}}
 return false;};return dfs(dfs,0,0);}
};
int main(){int id;
 while(scanf("%d%d",&n,&id)==2){G.clear();int u=0,c;V ks;
 for(int k=1;k<=n;k++){if(scanf("%d",&c)!=1)return 2;while(c--){G.push_back(((1<<k)-1)<<u);u+=k;}}
 for(int k=1;k<=n;k++){if(scanf("%d",&c)!=1)return 2;if(k>=3)while(c--)ks.push_back(k);}
 reverse(ks.begin(),ks.end());vector<S> cur{S({})};
 for(int k:ks){unordered_map<U,vector<S>> tab;
 for(auto&s:cur)for(int l=1;l<1<<n;l++)if(pc(l)==k){bool ok=true;
 for(int a=l;a&&ok;a&=a-1)for(int b=a&(a-1);b;b&=b-1)if(s.cl[lo(a)][lo(b)]){ok=false;break;}
 if(!ok)continue;V v=s.L;v.push_back(l);S t(move(v));auto&bk=tab[t.key];
 for(auto&o:bk)if(t.iso(o)){ok=false;break;}if(ok)bk.push_back(move(t));}
 cur.clear();for(auto&kv:tab)for(auto&s:kv.second)cur.push_back(move(s));}
 for(auto&s:cur){V L=s.L;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!s.cl[i][j])L.push_back((1<<i)|(1<<j));
 bool ok=true;for(int i=0;i<n;i++){int d=0;for(int l:L)d+=(l>>i)&1;if(d>16-n)ok=false;}
 if(ok){printf("%d %d %d",n,id,(int)G.size());for(int g:G)printf(" %d",g);
 sort(L.begin(),L.end());for(int l:L)printf(" %d",l);puts("");}}
 }}
'''
def build(d,name,src):
    f=Path(d)/(name+'.cpp');e=Path(d)/name;f.write_text(src)
    subprocess.run(['g++','-O3','-std=c++17',str(f),'-o',str(e)],check=True);return str(e)
@lru_cache(None)
def pack(cs,ls):
    if sum(c for c,t in cs)<sum(ls) or sum(t for c,t in cs)>len(ls):return False
    if not ls:return True
    k=ls[0]
    if k==2:return all(not t or c>=2 for c,t in cs) and len(ls)<=sum(c//2 for c,t in cs)
    return any(pack(tuple(sorted(cs[:i]+cs[i+1:]+((c-k,0),))),ls[1:])
               for i,(c,t) in enumerate(cs) if c>=k and (not i or cs[i-1]!=(c,t)))
def serialize(j):
    return ' '.join(map(str,[v for g,l in j for v in (len(g),len(l),*g,*l)]))
with tempfile.TemporaryDirectory() as d:
    ids={8:sorted({i for i,j in pairs}),10:sorted({j for i,j in pairs})}
    text='\n'.join(' '.join(map(str,(n,i)+P[n][i])) for n in ids for i in ids[n])
    db=defaultdict(list)
    for row in subprocess.check_output([build(d,'gen',gen)],input=text,text=True).splitlines():
        n,i,k,*v=map(int,row.split());g=tuple(v[:k]);l=tuple(v[k:])
        cs=tuple(sorted((18-n-sum(s>>j&1 for s in l),1) for j in range(n)))
        ls=tuple(sorted((s.bit_count() for s in l),reverse=True))
        db[n,i].append(((g,l),cs,ls))
jobs=[];sizes=Counter()
for i,j in pairs:
    for A,ca,la in db[8,i]:
        for B,cb,lb in db[10,j]:
            if not pack(ca,lb) or not pack(cb,la):continue
            u=max(s.bit_count() for s in A[0]);v=max(s.bit_count() for s in B[0])
            sizes[(u==6,v==6)]+=1
            if u!=6:jobs.append((A,B))
jobs=sorted(jobs)
print("8,10 actual skeleton pairs by (six-red p-group,six-blue p-group)",dict(sizes),
      "not excluded by coordinate searches",len(jobs),flush=True)
assert sum(sizes.values())==2800

# Generalized exact cover. A row assigns a nonempty disjoint bundle
# of opposite secants to one point. Points and secants are primary;
# red-blue pairs are at-most-once, or primary if no ordinary mixed line.
# Screen each completed cover for the eight-point restriction, followed
# by sign parity; do not identify a consistent sign system with realization.
solver=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;using V=vector<int>;using U=uint64_t;
int pc(int a){return __builtin_popcount(a);}int lo(int a){return __builtin_ctz(a);}
int ix[19][19][19],flat[19][19];V gr[2],ls[2];int ns[2]={8,10};
struct Row{int f,k;V js;};vector<Row> rows;
int leftc[256],rightc[256],sz[256],col[200000],up[200000],dn[200000],rid[200000],rt[200000],lt[200000],pos;
int nodes,leaves,obs,par,pass,cut,job;V chosen,first;
chrono::steady_clock::time_point deadline;
void addrow(const V&cs,Row r){int b=pos;
 for(int c:cs){int h=pos++;col[h]=c;rid[h]=rows.size();up[h]=up[c];dn[up[c]]=h;dn[h]=c;up[c]=h;sz[c]++;rt[h]=h+1;lt[h]=h-1;}
 rt[pos-1]=b;lt[b]=pos-1;rows.push_back(move(r));}
void cover(int c){rightc[leftc[c]]=rightc[c];leftc[rightc[c]]=leftc[c];
 for(int h=dn[c];h!=c;h=dn[h])for(int j=rt[h];j!=h;j=rt[j]){dn[up[j]]=dn[j];up[dn[j]]=up[j];sz[col[j]]--;}}
void uncover(int c){for(int h=up[c];h!=c;h=up[h])for(int j=lt[h];j!=h;j=lt[j]){
 sz[col[j]]++;dn[up[j]]=j;up[dn[j]]=j;}rightc[leftc[c]]=leftc[rightc[c]]=c;}
bool forbid8(){
 for(int x=0;x<19;x++)for(int i=0;i<19;i++)if(i!=x){
 int X=1<<x,I=1<<i;
 for(int ll=flat[x][i]&~(X|I);ll;ll&=ll-1){int l=lo(ll);
 for(int j=0;j<19;j++)if(!(flat[x][i]>>j&1)){
 for(int mm=flat[x][j]&~(X|1<<j);mm;mm&=mm-1){int m=lo(mm);
 int kn=flat[i][m]&~(I|1<<m),nn=flat[j][l]&~(1<<j|1<<l);
 for(int kk=kn;kk;kk&=kk-1){int k=lo(kk);
 if((flat[x][i]|flat[x][j])>>k&1)continue;
 for(int ns=nn&flat[x][k];ns;ns&=ns-1){int n=lo(ns);
 int used=X|I|1<<l|1<<j|1<<m|1<<k|1<<n;if(pc(used)!=7)continue;
 int ws=flat[i][j]&flat[k][l]&flat[m][n]&~used;
 for(;ws;ws&=ws-1){int w=lo(ws),t=used|1<<w,cc=0;
 for(int a=t;a;a&=a-1)for(int b=a&(a-1);b;b&=b-1)
   cc+=pc(flat[lo(a)][lo(b)]&t)-2;
 if(cc==48)return true; // eight triples each counted six times
 }
 }}}}}}return false;
}
struct Bits{array<U,16>d{};int rhs=0;};Bits basis[969];bool has[969];
bool parity(const V& L){
 fill(has,has+969,false);
 for(int s:L){if(pc(s)<3)continue;
 int a=lo(s),b=lo(s&(s-1)),out=((1<<19)-1)^s,z=lo(out);
 for(int jj=s;jj;jj&=jj-1)for(int kk=jj&(jj-1);kk;kk&=kk-1){
 int j=lo(jj),k=lo(kk);if(j==a&&k==b)continue;
 for(int tt=out&(out-1);tt;tt&=tt-1){int t=lo(tt);Bits v;
 for(auto tri:{array<int,3>{a,b,t},{a,b,z},{j,k,t},{j,k,z}}){
 int h=ix[tri[0]][tri[1]][tri[2]];v.d[h/64]^=1ull<<(h%64);
 v.rhs^=(tri[0]>tri[2])^(tri[1]>tri[2]);}
 bool inserted=false;for(int q=15;q>=0;q--)while(v.d[q]){
 int h=q*64+63-__builtin_clzll(v.d[q]);if(!has[h]){has[h]=true;basis[h]=v;inserted=true;break;}
 for(int u=0;u<=q;u++)v.d[u]^=basis[h].d[u];v.rhs^=basis[h].rhs;}
 // An inserted row is not a contradiction. It must not be used
 // again at smaller pivots during this insertion.
 if(!inserted&&v.rhs)return false;
 }}}return true;
}
void leaf(){
 leaves++;V L;for(int f:{0,1})for(int g:gr[f])L.push_back((g<<(8*f))|(1<<18));
 for(int h:chosen){auto&r=rows[h];int shift=r.f?0:8,owner=r.k+(r.f?8:0);
 for(int j:r.js)L.push_back((ls[1-r.f][j]<<shift)|(1<<owner));}
 for(int i=0;i<19;i++)for(int j=0;j<19;j++)flat[i][j]=(1<<i)|(1<<j);
 for(int s:L)for(int a=s;a;a&=a-1)for(int b=a&(a-1);b;b&=b-1)flat[lo(a)][lo(b)]=flat[lo(b)][lo(a)]=s;
 if(forbid8())obs++;else if(!parity(L))par++;else {pass++;if(first.empty())first=L;}
}
void dfs(){
 if(cut||pass)return;
 if(++nodes%256==0&&chrono::steady_clock::now()>=deadline){cut=1;return;}
 if(!rightc[0]){leaf();return;}
 int best=rightc[0];for(int c=rightc[best];c;c=rightc[c])if(sz[c]<sz[best])best=c;
 if(!sz[best])return;cover(best);
 for(int h=dn[best];h!=best&&!cut&&!pass;h=dn[h]){
 for(int j=rt[h];j!=h;j=rt[j])cover(col[j]);chosen.push_back(rid[h]);dfs();chosen.pop_back();
 for(int j=lt[h];j!=h;j=lt[j])uncover(col[j]);}uncover(best);
}
int main(int argc,char**argv){
 int nt=0;for(int i=0;i<19;i++)for(int j=i+1;j<19;j++)for(int k=j+1;k<19;k++){
 array<int,3> t{i,j,k};do{ix[t[0]][t[1]][t[2]]=nt;}while(next_permutation(t.begin(),t.end()));nt++;}
 int ms=atoi(argv[1]);
 while(scanf("%d",&job)==1){
 for(int f:{0,1}){int g,l;if(scanf("%d%d",&g,&l)!=2)return 2;gr[f].resize(g);ls[f].resize(l);
 for(int&x:gr[f])if(scanf("%d",&x)!=1)return 2;for(int&x:ls[f])if(scanf("%d",&x)!=1)return 2;}
 rows.clear();chosen.clear();first.clear();nodes=leaves=obs=par=pass=cut=0;
 int nbase=18+ls[0].size()+ls[1].size(),nc=nbase+80,weight=0;for(auto& v:ls)for(int s:v)weight+=pc(s);
 int prim=weight==80?nc:nbase;
 for(int c=0;c<=nc;c++){sz[c]=0;up[c]=dn[c]=c;if(c<=prim){leftc[c]=c-1;rightc[c]=c+1;}else leftc[c]=rightc[c]=c;}
 leftc[0]=prim;rightc[prim]=0;pos=nc+1;
 for(int f:{0,1})for(int k=0;k<ns[f];k++){int cap=ns[1-f];for(int s:ls[f])cap-=s>>k&1;
 V js;auto rec=[&](auto&&self,int from,int used)->void{
 if(used){V cs{1+k+(f?8:0)};for(int j:js)cs.push_back(19+j+(f?0:ls[0].size()));
 for(int t=used;t;t&=t-1){int j=lo(t);cs.push_back(nbase+1+(f?j*10+k:k*10+j));}
 addrow(cs,{f,k,js});}
 for(int j=from;j<(int)ls[1-f].size();j++){int s=ls[1-f][j];if(!(used&s)&&pc(s|used)<=cap){js.push_back(j);self(self,j+1,s|used);js.pop_back();}}};
 rec(rec,0,0);}
 assert(pos<200000);deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);dfs();
 printf("%d %d %d %d %d %d %d",job,cut,nodes,leaves,obs,par,pass);for(int s:first)printf(" %d",s);puts("");fflush(stdout);
 }}
'''
# Stop Gaussian elimination for a row immediately after inserting its
# leading pivot. Keep this explicit to avoid spurious lower pivots.
solver=solver.replace('q>=0;q--)while(v.d[q])','q>=0&&!inserted;q--)while(v.d[q])')
with tempfile.TemporaryDirectory() as d:
    exe=build(d,'search',solver)
    def search(ids,ms):
        txt='\n'.join(str(i)+' '+serialize(jobs[i]) for i in ids)
        return [list(map(int,r.split())) for r in subprocess.check_output([exe,str(ms)],input=txt,text=True).splitlines()]
    result={r[0]:r for r in search(range(len(jobs)),max(25,80000//max(len(jobs),1)))}
    remaining=[i for i,r in result.items() if r[1]]
    print("first sweep",len(jobs),"timeout",len(remaining),"parity survivors",sum(r[6] for r in result.values()),flush=True)
    if remaining:
        for r in search(remaining,max(50,95000//len(remaining))):result[r[0]]=r
    pending=[];summary=Counter();counts=Counter()
    for i,r in result.items():
        _,cut,n,lv,o,pa,passed,*L=r
        key='incomplete' if cut else 'parity survivor' if passed else 'no abstract cover' if not lv else 'all covers rejected'
        summary[key]+=1
        if not cut and not passed:
            counts['completed covers']+=lv;counts['eight-point']+=o;counts['parity']+=pa
        else:pending.append(i)
    print("8,10 residual exact-cover jobs",dict(summary),"exhausted-job screening",dict(counts),flush=True)
    print("parity-survivor examples (job; global maximal line masks, p=18)",
          [(i,r[7:]) for i,r in result.items() if r[6]][:2],flush=True)
    raw='\n'.join(str(i)+' '+serialize(jobs[i]) for i in pending).encode()
    blob=base64.b85encode(zlib.compress(raw,9)).decode()
    print("pending job records size",len(blob),"format id then twice (#groups,#offsecants,group masks,off masks)",
          blob if len(blob)<12000 else 'too large; deterministic indices '+str(pending),flush=True)
```
