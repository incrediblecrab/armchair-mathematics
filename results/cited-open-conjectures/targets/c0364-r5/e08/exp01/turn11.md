```python
from itertools import combinations
from collections import defaultdict, Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np

def lr2(a,b,v):
    if any(x>y for x,y in zip(a,v)): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={p:k for k,p in enumerate(cells)}
    top=[idx.get((i-1,j),-1) for i,j in cells]
    right=[idx.get((i,j+1),-1) for i,j in cells]
    w=[0]*len(cells); used=[0]*len(b)
    def dfs(k,lim):
        if k==len(cells): return 1
        lo=w[top[k]]+1 if top[k]>=0 else 0
        hi=min(cells[k][0],len(b)-1,w[right[k]] if right[k]>=0 else len(b))
        ans=0
        for z in range(lo,hi+1):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]): continue
            used[z]+=1; w[k]=z; ans+=dfs(k+1,lim-ans); used[z]-=1
            if ans==lim: break
        return ans
    return dfs(0,2)

horn=[]
for r in range(1,8):
    items=[];by=defaultdict(list)
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        item=(sum(1<<j for j in I),p); items.append(item); by[sum(p)].append(item)
    for pos,(i,a) in enumerate(items):
        for j,b in items[pos:]:
            for k,v in by[sum(a)+sum(b)]:
                if lr2(a,b,v)==1:
                    horn.append((i,j,k))
                    if i!=j: horn.append((j,i,k))
I,J,K=np.array(sorted(horn)).T
assert len(set(horn))==len(I)==8499
bits=np.array([i.bit_count() for i in range(256)])
E=np.array([bits[J&((1<<j)-1)]-bits[K&((1<<j)-1)] for j in range(1,8)]).T
U,ix=np.unique(E,axis=0,return_inverse=True)
assert U.min()==0
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using G=array<int,7>;using P=array<int,8>;using Key=array<unsigned char,21>;
template<class T>T rev(T a){reverse(a.begin(),a.end());return a;}
template<class T>int sum(T a){return accumulate(a.begin(),a.end(),0);}
int pc(int i){return __builtin_popcount(i);}
int mask(G a){int r=0;for(int j=0;j<7;j++)if(a[j])r|=1<<j;return r;}
int pack(G a){int r=0;for(int i=6;i>=0;i--)r=8*r+a[i];return r;}
P part(G a){P p{};for(int i=6;i>=0;i--)p[i]=p[i+1]+a[i];return p;}
P plusp(P a,P b){for(int i=0;i<8;i++)a[i]+=b[i];return a;}
int dot(G a,G b){return inner_product(a.begin(),a.end(),b.begin(),0);}
array<int,256> sums(P p){array<int,256>s{};for(int m=1;m<256;m++)s[m]=s[m&(m-1)]+p[__builtin_ctz(m)];return s;}
int lr(P mu,P a,P nu,int cap){
    int len=0,row[64],top[64],right[64],word[64],used[8]{},start[8];
    int last=7;while(last>=0&&!a[last])last--;
    for(int i=0;i<8;i++){
        if(nu[i]<mu[i])return 0;
        start[i]=len;
        for(int j=nu[i]-1;j>=mu[i];j--){
            assert(len<64);row[len]=min(i,last);right[len]=j<nu[i]-1?len-1:-1;top[len]=-1;
            if(i&&j>=mu[i-1]&&j<nu[i-1])top[len]=start[i-1]+nu[i-1]-1-j;
            len++;
        }
    }
    assert(len==sum(a));
    auto dfs=[&](auto&&self,int k,int lim)->int{
        if(k==len)return 1;
        int n=0,lo=top[k]<0?0:word[top[k]]+1,hi=right[k]<0?row[k]:min(row[k],word[right[k]]);
        for(int z=lo;z<=hi;z++)if(used[z]<a[z]&&(!z||used[z]<used[z-1])){
            word[k]=z;used[z]++;n+=self(self,k+1,lim-n);used[z]--;
            if(n==lim)break;
        }
        return n;
    };return dfs(dfs,0,cap);
}
Key key(G a,G b,G v){
    array<G,3>t{a,b,rev(v)};sort(t.begin(),t.end());auto s=t;
    for(auto&x:s)x=rev(x);sort(s.begin(),s.end());t=min(t,s);
    Key k;int p=0;for(auto g:t)for(int x:g){assert(x>=0&&x<256);k[p++]=x;}return k;
}
struct Gen{array<unsigned char,7>b,v;array<unsigned char,8>d;};
struct Def{P d;G lo,diff;int mb=0,mv=0;array<unsigned char,256>ss;};
struct Lower{P alpha;int w;const vector<Gen>* list;};
int main(){
    auto t0=chrono::steady_clock::now();
    int n,m;cin>>n>>m;vector<array<int,3>> horn(n);vector<G> U(m);
    for(auto&h:horn)cin>>h[0]>>h[1]>>h[2];for(auto&u:U)for(auto&x:u)cin>>x;
    sort(horn.begin(),horn.end(),[](auto a,auto b){return a[2]<b[2];});
    vector<int> stops(m);for(auto h:horn)stops[h[2]]++;partial_sum(stops.begin(),stops.end(),stops.begin());
    vector<int> am(m);vector<array<int,128>> add(m);
    for(int i=0;i<m;i++){am[i]=mask(U[i]);for(int f=1;f<128;f++)add[i][f]=add[i][f&(f-1)]+U[i][__builtin_ctz(f)];}
    int L[128]{};for(int i=0;i<128;i++){int b=1;for(int j=0;j<7;j++)if(i>>j&1)b=1;else L[i]+=b++;}
    unordered_map<int,vector<int>>fc;
    unordered_map<uint64_t,vector<Gen>> old;
    for(int width=2;width<=6;width++){
        vector<vector<Def>> ds(8*width+1);int end=1;for(int j=0;j<8;j++)end*=width-1;
        for(int code=0;code<end;code++){
            Def x{};int tmp=code;
            for(int i=0;i<8;i++){x.d[i]=1+tmp%(width-1);tmp/=width-1;}
            if(width==6&&x.d>rev(x.d))continue;
            for(int j=0;j<7;j++){
                x.diff[j]=x.d[j]-x.d[j+1];x.lo[j]=max(0,-x.diff[j]);
                if(x.diff[j]<0)x.mb|=1<<j;if(x.diff[j]>0)x.mv|=1<<j;
            }
            auto ss=sums(x.d);copy(ss.begin(),ss.end(),x.ss.begin());ds[sum(x.d)].push_back(x);
        }
        map<Key,int> cur;G ga{};
        long long profiles=0,minima=0,small=0,peeled=0,generators=0;
        uint64_t fp=14695981039346656037ULL;
        auto mix=[&](int x){fp^=(uint32_t)x;fp*=1099511628211ULL;};
        auto scan=[&](){
            int ma=mask(ga);if(L[ma]>12||(width==6&&ga>rev(ga)))return;
            P alpha=part(ga);auto as=sums(alpha);uint64_t prefix=uint64_t(pack(ga))<<14;
            vector<pair<uint64_t,pair<P,int>>> subs;
            G sub{};
            auto enumerate=[&](auto&&self,int j)->void{
                if(j==7){
                    if(sub!=ga&&sum(sub)>=2){
                        G r;for(int i=0;i<7;i++)r[i]=ga[i]-sub[i];
                        subs.push_back({uint64_t(pack(sub))<<14,{part(r),sum(r)}});
                    }return;
                }
                for(sub[j]=int(ga[j]>0);sub[j]<=ga[j];sub[j]++)self(self,j+1);
            };enumerate(enumerate,0);
            sort(subs.begin(),subs.end(),[](auto&a,auto&b){return a.second.second<b.second.second;});
            unordered_map<int,vector<Lower>> refs;
            vector<int> off(m+1),cs;vector<unsigned char>ks;
            for(int i=0,ptr=0;i<m;i++){
                array<int,256>best;best.fill(-1000);
                for(;ptr<stops[i];ptr++){auto h=horn[ptr];best[h[1]]=max(best[h[1]],1-as[h[0]]);}
                for(int k=0;k<256;k++)if(best[k]>-1000){ks.push_back(k);cs.push_back(best[k]);}
                off[i+1]=ks.size();
            }
            vector<int>critical,need(m);
            for(const Def& x:ds[as[255]]){
                if(width==6&&ga==rev(ga)){
                    P y=x.d;for(auto &z:y)z=width-z;if(x.d>min(y,rev(y)))continue;
                }
                int si=ma|(x.mb<<7)|(x.mv<<14);auto it=fc.find(si);
                if(it==fc.end()){
                    vector<int>fs;for(int f=0;f<128;f++){
                        int b=x.mb|f,v=x.mv|f,p=pc(ma)+pc(b)+pc(v);
                        if(L[ma]+L[b]+L[v]==12&&p>=12&&p<=17)fs.push_back(f);
                    }it=fc.emplace(si,move(fs)).first;
                }
                if(it->second.empty())continue;
                critical.clear();
                for(int i=0;i<m;i++){
                    int mx=-1000;for(int j=off[i];j<off[i+1];j++)mx=max(mx,cs[j]+x.ss[ks[j]]);
                    if((need[i]=mx-dot(U[i],x.lo))>0)critical.push_back(i);
                }
                for(int f:it->second){
                    profiles++;int s=(x.mb|f)|((x.mv|f)<<7);
                    G base=x.lo;for(int j=0;j<7;j++)base[j]+=(f>>j)&1;
                    vector<int>ids,req;bool impossible=false;
                    for(int i:critical)if(int v=need[i]-add[i][f];v>0){
                        if(!add[i][f]){impossible=true;break;}ids.push_back(i);req.push_back(v);
                    }
                    if(impossible)continue;
                    vector<G>sols;
                    if(ids.empty())sols.push_back(base);
                    else{
                        set<G>seen;
                        auto dfs=[&](auto&&self,G z)->void{
                            if(!seen.insert(z).second)return;
                            int pick=-1,num=8,ess=0;
                            for(int p=0;p<(int)ids.size();p++){
                                int i=ids[p],val=dot(U[i],z)-req[p],m=am[i]&f;
                                if(val<0&&pc(m)<num){pick=p;num=pc(m);}
                                for(int j=0;j<7;j++)if(val<U[i][j])ess|=1<<j;
                            }
                            if(pick<0){
                                if(mask(z)&~ess)return;
                                for(int j=0;j<7;j++)z[j]+=base[j];sols.push_back(z);return;
                            }
                            for(int q=am[ids[pick]]&f;q;q&=q-1){int j=__builtin_ctz(q);z[j]++;self(self,z);z[j]--;}
                        };dfs(dfs,G{});sort(sols.begin(),sols.end());
                    }
                    for(G gb:sols){
                        minima++;G gv;for(int j=0;j<7;j++)gv[j]=gb[j]+x.diff[j];
                        if(width==6&&(sum(gb)<width||sum(gv)<width)){small++;continue;}
                        auto rr=refs.find(s);
                        if(rr==refs.end()){
                            vector<Lower>v;
                            for(auto &[p,a]:subs)if(auto jt=old.find(p|s);jt!=old.end())
                                v.push_back({a.first,a.second,&jt->second});
                            rr=refs.emplace(s,move(v)).first;
                        }
                        bool removed=false;
                        for(auto &lower:rr->second){
                            for(const Gen &h:*lower.list){
                                bool ok=true;G rb;P rd;
                                for(int j=0;j<7;j++)if((rb[j]=gb[j]-h.b[j])<0||gv[j]<h.v[j]){ok=false;break;}
                                if(!ok)continue;
                                for(int j=0;j<8;j++)if((rd[j]=x.d[j]-h.d[j])<0||rd[j]>lower.w){ok=false;break;}
                                if(!ok)continue;
                                if(lower.w==1){removed=true;break;}
                                P rm=part(rb);if(lr(rm,lower.alpha,plusp(rm,rd),1)){removed=true;break;}
                            }
                            if(removed)break;
                        }
                        if(removed){peeled++;continue;}
                        generators++;
                        if(width<6){
                            Gen h;copy(gb.begin(),gb.end(),h.b.begin());copy(gv.begin(),gv.end(),h.v.begin());
                            copy(x.d.begin(),x.d.end(),h.d.begin());old[prefix|s].push_back(h);
                        }else{
                            Key k=key(ga,gb,gv);
                            if(!cur.count(k)){
                                P mu=part(gb);int c=lr(mu,alpha,plusp(mu,x.d),11);
                                cur.emplace(k,c);
                            }
                        }
                        for(int v:ga)mix(v);for(int v:x.d)mix(v);mix(f);for(int v:gb)mix(v);
                    }
                }
            }
        };
        auto cols=[&](auto&&self,int left,int j)->void{
            if(!left){scan();return;}
            for(int i=j;i<7;i++){ga[i]++;self(self,left-1,i);ga[i]--;}
        };cols(cols,width,0);
        cout<<"width "<<width<<" profiles "<<profiles<<" all common-shift minima "<<minima<<" other arm narrower "<<small
            <<" inherited "<<peeled<<" generators "<<generators<<" canonical (width 6 only) "<<cur.size()
            <<" FNV64 "<<hex<<fp<<dec<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
        if(width==6){
            ofstream out("width6.bin",ios::binary);
            for(auto&[k,v]:cur){out.write((char*)k.data(),21);out.put(v);}
        }
    }
}
'''
with TemporaryDirectory(prefix="s9w6_") as name:
    wd=Path(name); (wd/"scan.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","scan.cpp","-o","run"],cwd=wd,check=True)
    data=f"{len(I)} {len(U)}\n"+"".join(f"{i} {k} {j}\n" for i,k,j in zip(I,K,ix.ravel()))+"".join(" ".join(map(str,row))+"\n" for row in U)
    subprocess.run(["./run"],cwd=wd,input=data.encode(),timeout=277,check=True)
    raw=(wd/"width6.bin").read_bytes()
    assert len(raw)%22==0
    arr=np.frombuffer(raw,dtype=np.uint8).reshape(-1,22)
    print("minimum width 6 exact histogram (11 capped)",sorted(Counter(map(int,arr[:,21])).items()),
          "sorted key/count SHA256",sha256(raw).hexdigest())
    k=int(arr[:,21].argmin()); z=arr[k,:21].reshape(3,7).tolist()
    p=[tuple(sum(g[j:]) for j in range(8)) for g in z]
    q,r=divmod(sum(map(sum,p)),8); assert r==0
    print("smallest-count control lambda,mu,nu",p[0],p[1],tuple(q-y for y in p[2][::-1]),"count",int(arr[k,21]))
```
