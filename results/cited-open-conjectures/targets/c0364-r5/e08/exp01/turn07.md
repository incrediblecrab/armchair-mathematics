```python
from itertools import combinations
from collections import defaultdict, Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np

def small_lr(a,b,v):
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
    items=[]; by=defaultdict(list)
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        item=(sum(1<<j for j in I),p); items.append(item); by[sum(p)].append(item)
    for t,(i,a) in enumerate(items):
        for j,b in items[t:]:
            for k,v in by[sum(a)+sum(b)]:
                if small_lr(a,b,v)==1:
                    horn.append((i,j,k))
                    if i!=j: horn.append((j,i,k))
assert len(set(horn))==len(horn)==8499
I,J,K=np.array(sorted(horn)).T
bits=np.array([i.bit_count() for i in range(256)])
E=np.array([bits[J&((1<<j)-1)]-bits[K&((1<<j)-1)] for j in range(1,8)]).T
U,ix=np.unique(E,axis=0,return_inverse=True)
assert U.min()==0

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using G=array<int,7>; using P=array<int,8>;
int pc(int m){return __builtin_popcount(m);}
int mask(G a){int r=0;for(int j=0;j<7;j++)if(a[j])r|=1<<j;return r;}
P part(G a){P p{};for(int j=6;j>=0;j--)p[j]=p[j+1]+a[j];return p;}
P plusp(P a,P b){for(int j=0;j<8;j++)a[j]+=b[j];return a;}
int dot(G a,G b){return inner_product(a.begin(),a.end(),b.begin(),0);}
array<int,256> sums(P p){
    array<int,256>s{};for(int m=1;m<256;m++)s[m]=s[m&(m-1)]+p[__builtin_ctz(m)];return s;
}
int lr(P mu,P a,P nu,int cap){
    for(int i=0;i<8;i++)if(nu[i]<mu[i]||a[i]<0)return 0;
    assert(accumulate(a.begin(),a.end(),0)+accumulate(mu.begin(),mu.end(),0)==accumulate(nu.begin(),nu.end(),0));
    int len=0, top[64],right[64],row[64],word[64],used[8]{};
    for(int i=0;i<8;i++)for(int j=nu[i]-1;j>=mu[i];j--){
        assert(len<64);row[len]=i;right[len]=(j<nu[i]-1)?len-1:-1;top[len]=-1;
        if(i && j>=mu[i-1] && j<nu[i-1])
            top[len]=len-(nu[i]-1-j)-(nu[i-1]-mu[i-1])+(nu[i-1]-1-j);
        assert(top[len]<len);
        len++;
    }
    auto dfs=[&](auto&&self,int k,int lim)->int{
        if(k==len)return 1;
        int ans=0,lo=top[k]<0?0:word[top[k]]+1,hi=right[k]<0?row[k]:min(row[k],word[right[k]]);
        for(int z=lo;z<=hi;z++){
            if(used[z]>=a[z] || (z&&used[z]>=used[z-1]))continue;
            word[k]=z;used[z]++;ans+=self(self,k+1,lim-ans);used[z]--;
            if(ans==lim)break;
        }
        return ans;
    };
    return dfs(dfs,0,cap);
}
struct Gen{int w;G a,b,v;P d;};
using Key=array<unsigned char,21>;
Key canonical(G a,G b,G v){
    reverse(v.begin(),v.end());
    array<G,3> z{a,b,v};sort(z.begin(),z.end());auto y=z;
    for(auto &e:y)reverse(e.begin(),e.end());sort(y.begin(),y.end());z=min(y,z);
    Key k{};int n=0;for(auto e:z)for(int x:e){assert(x>=0&&x<=255);k[n++]=x;}
    return k;
}
int main(){
    int n,m;cin>>n>>m;vector<array<int,3>> horn(n);vector<G> U(m);
    for(auto &h:horn)cin>>h[0]>>h[1]>>h[2];for(auto &u:U)for(auto &x:u)cin>>x;
    vector<array<int,128>> add(m);
    for(int r=0;r<m;r++)for(int f=1;f<128;f++)add[r][f]=add[r][f&(f-1)]+U[r][__builtin_ctz(f)];
    int L[128]{};
    for(int i=0;i<128;i++){int n=1;for(int j=0;j<7;j++)if(i>>j&1)n=1;else L[i]+=n++;}
    map<int,vector<Gen>> old,now;
    map<Key,int> counts;
    for(int width=2;width<=4;width++){
        map<Key,int> cur;long long profiles=0,feas=0,minima=0,inherited=0,ng=0,nodes=0,nontrivial=0;
        int peak=0;uint64_t trace=14695981039346656037ULL;
        auto mix=[&](int v){trace^=uint32_t(v);trace*=1099511628211ULL;};
        G ga{};
        auto scan=[&](){
            int ma=mask(ga);if(L[ma]>12)return;
            P alpha=part(ga);auto as=sums(alpha);int weight=as[255];
            vector<int> rhs0(n);for(int i=0;i<n;i++)rhs0[i]=1-as[horn[i][0]];
            int nd=1;for(int j=0;j<8;j++)nd*=width-1;
            for(int code=0;code<nd;code++){
                int tmp=code,tot=0;P delta{};for(int i=0;i<8;i++){delta[i]=1+tmp%(width-1);tmp/=width-1;tot+=delta[i];}
                if(tot!=weight)continue;
                G lo{},diff{};int mb0=0,mv0=0;
                for(int j=0;j<7;j++){
                    diff[j]=delta[j]-delta[j+1];lo[j]=max(0,-diff[j]);
                    if(diff[j]<0)mb0|=1<<j;if(diff[j]>0)mv0|=1<<j;
                }
                vector<int> fs;
                for(int f=0;f<128;f++){int b=mb0|f,v=mv0|f,g=pc(ma)+pc(b)+pc(v);
                    if(L[ma]+L[b]+L[v]==12 && g>=12 && g<=17)fs.push_back(f);}
                if(fs.empty())continue;
                auto ds=sums(delta);vector<int> req(m,-1000),need(m);vector<int> critical;
                for(int i=0;i<n;i++){auto h=horn[i];req[h[2]]=max(req[h[2]],rhs0[i]+ds[h[1]]);}
                for(int i=0;i<m;i++)if((need[i]=req[i]-dot(U[i],lo))>0)critical.push_back(i);
                for(int f:fs){
                    profiles++;int mb=mb0|f,mv=mv0|f,skey=ma|(mb<<7)|(mv<<14);
                    G base=lo;for(int j=0;j<7;j++)base[j]+=(f>>j)&1;
                    vector<int> ids,reqs;bool empty=false;
                    for(int i:critical)if(int v=need[i]-add[i][f];v>0){
                        if(!add[i][f]){empty=true;break;}
                        ids.push_back(i);reqs.push_back(v);
                    }
                    mix(ma);for(int x:ga)mix(x);mix(code);mix(f);
                    if(empty){mix(-1);continue;}
                    vector<G> sols;
                    if(ids.empty())sols.push_back(base);
                    else{
                        vector<int> moves;for(int i:ids)moves.push_back(mask(U[i])&f);
                        set<G> seen;
                        auto dfs=[&](auto&&self,G x)->void{
                            if(!seen.insert(x).second)return;nodes++;
                            int pick=-1,num=8;
                            vector<int> slack(ids.size());
                            for(int p=0;p<(int)ids.size();p++){
                                slack[p]=dot(U[ids[p]],x)-reqs[p];
                                if(slack[p]<0&&pc(moves[p])<num){pick=p;num=pc(moves[p]);}
                            }
                            if(pick<0){
                                for(int j=0;j<7;j++)if(x[j]){
                                    bool essential=false;
                                    for(int p=0;p<(int)ids.size();p++)if(slack[p]<U[ids[p]][j]){essential=true;break;}
                                    if(!essential)return;
                                }
                                for(int j=0;j<7;j++)x[j]+=base[j];sols.push_back(x);return;
                            }
                            for(int g=moves[pick];g;g&=g-1){int j=__builtin_ctz(g);x[j]++;self(self,x);x[j]--;}
                        };
                        dfs(dfs,G{});sort(sols.begin(),sols.end());
                    }
                    if(!sols.empty())feas++;peak=max(peak,(int)sols.size());
                    mix(sols.size());
                    for(G gb:sols){
                        minima++;if(gb!=base)nontrivial++;for(int x:gb)mix(x);
                        G gv;for(int j=0;j<7;j++)gv[j]=gb[j]+diff[j];
                        bool sub=false;
                        if(auto it=old.find(skey);it!=old.end())for(const auto &h:it->second){
                            G ra,rb;P rd;bool ok=true;
                            for(int j=0;j<7;j++)
                                if((ra[j]=ga[j]-h.a[j])<0||(rb[j]=gb[j]-h.b[j])<0||gv[j]<h.v[j]){ok=false;break;}
                            if(!ok)continue;
                            for(int j=0;j<8;j++)if((rd[j]=delta[j]-h.d[j])<0||rd[j]>width-h.w){ok=false;break;}
                            if(!ok)continue;
                            if(width-h.w==1){sub=true;break;}
                            P rm=part(rb);
                            if(lr(rm,part(ra),plusp(rm,rd),1)){sub=true;break;}
                        }
                        if(sub){inherited++;continue;}
                        now[skey].push_back({width,ga,gb,gv,delta});ng++;
                        Key k=canonical(ga,gb,gv);
                        if(!counts.count(k)){P mu=part(gb);counts[k]=lr(mu,alpha,plusp(mu,delta),12);}
                        cur[k]=counts[k];
                    }
                }
            }
        };
        auto cols=[&](auto&&self,int left,int j)->void{
            if(!left){scan();return;}
            for(int i=j;i<7;i++){ga[i]++;self(self,left-1,i);ga[i]--;}
        };
        cols(cols,width,0);
        string file="basis"+to_string(width);
        ofstream out(file,ios::binary);
        for(auto &[k,c]:cur){out.write((char*)k.data(),21);out.put(c);}
        out.close();
        cout<<"marked width "<<width<<" profiles "<<profiles<<" feasible "<<feas
            <<" minima "<<minima<<" nonbaseline minima "<<nontrivial<<" largest frontier "<<peak
            <<" frontier DFS nodes "<<nodes<<" inherited "<<inherited<<" generators "<<ng
            <<" symmetry orbits "<<cur.size()<<" frontier replay FNV64 "<<hex<<trace<<dec<<endl;
        for(auto &[s,v]:now)old[s].insert(old[s].end(),v.begin(),v.end());now.clear();
    }
}
'''
with TemporaryDirectory(prefix="s9width4_") as name:
    wd=Path(name); (wd/"scan.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","scan.cpp","-o","scan"],cwd=wd,check=True)
    data=f"{len(I)} {len(U)}\n"+"".join(f"{i} {k} {j}\n" for i,k,j in zip(I,K,ix.ravel()))+"".join(" ".join(map(str,row))+"\n" for row in U)
    subprocess.run(["./scan"],cwd=wd,input=data.encode(),check=True,timeout=240)
    union={}
    for width in (2,3,4):
        raw=(wd/f"basis{width}").read_bytes()
        assert len(raw)%22==0
        entries={raw[i:i+21]:raw[i+21] for i in range(0,len(raw),22)}
        assert all(union.get(k,v)==v for k,v in entries.items())
        new={k:v for k,v in entries.items() if k not in union}; union.update(entries)
        hist=Counter(entries.values()); totalhist=Counter(union.values())
        print("width",width,"distinct new generator orbits",len(new),
              "marked histogram (12 capped)",sorted(hist.items()),"cumulative",sorted(totalhist.items()),
              "sorted key+count byte SHA256",sha256(raw).hexdigest(),flush=True)
        if new:
            k=min(new,key=lambda k:(new[k],k)); z=[tuple(k[i:i+7]) for i in (0,7,14)]
            p=[tuple(sum(g[j:]) for j in range(8)) for g in z]
            q,rem=divmod(sum(map(sum,p)),8); assert not rem
            print("lowest new control",p[0],p[1],tuple(q-y for y in p[2][::-1]),"count",new[k],flush=True)
    print("basis orbits with any side width <=4:",len(union),"below four",sum(v<4 for v in union.values()))
```
