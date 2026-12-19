```python
from ctypes.util import find_library
from shutil import which
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess

print("Exact backends:", {s: which(s) for s in ("normaliz","sage","4ti2-zsolve","zsolve")},
      {s: find_library(s) for s in ("normaliz","isl","cddgmp")}, flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using P=array<int,6>;
using Z=uint64_t;
using V=vector<Z>;
using Key=uint64_t;
constexpr int W=5, B=6;
static_assert(W*10 < (1<<B));
Key key(int l,int m,int v){return ((Key(l)<<16)|m)<<16|v;}
vector<P> p;
vector<int> sizep;
map<P,int> ids;
struct Split{int a,c,n;};
vector<vector<Split>> sp;
void parts(P &x,int i,int top){
    if(i==6){ids[x]=p.size();p.push_back(x);int n=0;for(int y:x)n+=y;sizep.push_back(n);return;}
    for(int y=0;y<=top;y++){x[i]=y;parts(x,i+1,y);}
}
bool sub(const P&a,const P&b){for(int i=0;i<6;i++)if(a[i]>b[i])return false;return true;}
struct LR{
    P l{},m{},d{},used{};
    int suf[7]{},a[6][6]{},lim;
    V out;
    void row(int r,Z z){
        int hi[6],lo[6],caps[6],hs=0,ls=0,c=r?l[r-1]-l[r]:d[0];
        for(int s=0;s<=r;s++){
            hi[s]=min(m[s]-used[s],s?used[s-1]-used[s]:d[r]);
            lo[s]=max(0,m[s]-used[s]-suf[r+1]);
            if(hi[s]<lo[s])return;
            hs+=hi[s];ls+=lo[s];caps[s]=c;if(r)c+=a[r-1][s];
        }
        if(hs<d[r]||ls>d[r])return;
        if(r==5){
            int pref=0;
            for(int s=0;s<6;s++){pref+=lo[s];if(pref>caps[s])return;}
            assert(ls==d[r]);out.push_back(z);return;
        }
        fill(r,0,d[r],hs,ls,hi,lo,caps,z);
    }
    void fill(int r,int s,int left,int hs,int ls,const int*hi,const int*lo,const int*caps,Z z){
        if(lim&&(int)out.size()>=lim)return;
        if(s>r){
            assert(!left);
            for(int j=0;j<=r;j++)used[j]+=a[r][j];
            row(r+1,z);
            for(int j=0;j<=r;j++)used[j]-=a[r][j];
            return;
        }
        hs-=hi[s];ls-=lo[s];
        int bot=max(lo[s],left-hs),top=min({hi[s],left-ls,caps[s]-d[r]+left});
        for(int x=bot;x<=top;x++){
            a[r][s]=x;
            Z t=z;
            if(s<r)t+=Z(x)<<(B*(r*(r-1)/2+s));
            fill(r,s+1,left-x,hs,ls,hi,lo,caps,t);
        }
    }
    LR(int L,int M,int T,int q,int limit):lim(limit){
        for(int i=5;i>=0;i--){
            l[i]=q*p[L][i];m[i]=q*p[M][i];d[i]=q*p[T][i]-l[i];suf[i]=suf[i+1]+d[i];
        }
        row(0,0);
    }
};
void show(int l,int m,int v,const V&f,Z z,int q,int n){
    cout<<"MISS q="<<q<<" scaled count="<<n<<" partitions";
    for(int i:{l,m,v}){cout<<" (";for(auto y:p[i])cout<<y<<",";cout<<")";}
    cout<<" compressed base arrays then extra (row r=2..5, labels 1..r-1):";
    V t=f;t.push_back(z);for(Z x:t){cout<<" (";for(int i=0;i<10;i++)cout<<((x>>(B*i))%64)<<",";cout<<")";}cout<<endl;exit(0);
}
struct Rec{V f,z;};
struct Tri{int l,m,v,covered; V f;};
unordered_map<Key,Rec> known;
vector<vector<Tri>> tris(W+1);
int atoms(int covered,int q){
    int n=0;
    for(int i=0;i<=q;i++)for(int j=0;i+j<=q;j++){
        int mask=(i>0)+2*(j>0)+4*(i+j<q);
        n+=!(covered&(1<<mask));
    }
    return n;
}
void check(const Tri&t,int q,const V&z){
    unordered_set<Z> sums;
    for(int i=0;i<=q;i++)for(int j=0;j<=q-i;j++)
        sums.insert(i*t.f[0]+j*t.f[1]+(q-i-j)*t.f[2]);
    assert(sums.size()==size_t((q+1)*(q+2)/2));
    for(auto x:z)if(!sums.count(x))show(t.l,t.m,t.v,t.f,x,q,z.size());
    assert(z.size()==sums.size());
}
int main(){
    P x{};parts(x,0,W);int np=p.size();sp.resize(np);
    for(int i=0;i<np;i++)for(int a=0;a<np;a++){
        P c;for(int j=0;j<6;j++)c[j]=p[i][j]-p[a][j];
        auto it=ids.find(c);if(it!=ids.end())sp[i].push_back({a,it->second,sizep[a]});
    }
    for(int w=1;w<=W;w++){
        long long nb=0,nz=0,ng=0,ntg=0;
        map<int,long long> hist;
        for(int v=0;v<np;v++)if(p[v][0]==w){
            vector<vector<int>> by(sizep[v]+1);
            for(int i=0;i<np;i++)if(!p[i][5]&&sub(p[i],p[v]))by[sizep[i]].push_back(i);
            for(int sl=0;sl<=sizep[v];sl++)for(int l:by[sl])for(int m:by[sizep[v]-sl]){
                V f=LR(l,m,v,1,0).out;if(f.empty())continue;
                sort(f.begin(),f.end());
                V z=LR(l,m,v,2,0).out;
                bool tri=f.size()==3&&f[0]+f[2]!=2*f[1];
                unordered_set<Z> g(z.begin(),z.end());assert(g.size()==z.size());
                int covered=0;
                for(auto sv:sp[v]){
                    if(!p[sv.a][0]||!p[sv.c][0]||sv.a>sv.c)continue;
                    if(g.empty()&&!tri)break;
                    for(auto sa:sp[l])for(auto sb:sp[m]){
                        if(sa.n+sb.n!=sv.n)continue;
                        Key ka=key(sa.a,sb.a,sv.a),kc=key(sa.c,sb.c,sv.c);
                        if(sv.a==sv.c&&ka>kc)continue;
                        auto ia=known.find(ka),ic=known.find(kc);
                        if(ia==known.end()||ic==known.end())continue;
                        auto &a=ia->second,&c=ic->second;
                        if(!g.empty()){
                            if((a.z.size()==1&&c.z.size()==z.size())||
                               (c.z.size()==1&&a.z.size()==z.size()))g.clear();
                            else for(auto X:a.z)for(auto Y:c.z)g.erase(X+Y);
                        }
                        if(tri){
                            assert(min(a.f.size(),c.f.size())==1);
                            int mask=0;
                            for(auto X:a.f)for(auto Y:c.f){
                                auto it=find(f.begin(),f.end(),X+Y);assert(it!=f.end());
                                mask|=1<<(it-f.begin());
                            }
                            for(int s=mask;s;s=(s-1)&mask)covered|=1<<s;
                        }
                    }
                }
                nb++;nz+=z.size();ng+=g.size();if(!g.empty())hist[f.size()]+=g.size();
                if(tri){
                    Tri t{l,m,v,covered,f};check(t,2,z);
                    assert(atoms(covered,2)==(int)g.size());
                    ntg+=g.size();tris[w].push_back(t);
                }
                if(w<W)known.emplace(key(l,m,v),Rec{move(f),move(z)});
            }
        }
        cout<<"q=2 width="<<w<<" nonempty="<<nb<<" hives="<<nz<<" generators="<<ng
            <<" noncollinear_three="<<tris[w].size()<<" generators_at_these="<<ntg
            <<" generators_by_base_count=";for(auto kv:hist)cout<<kv.first<<":"<<kv.second<<" ";cout<<endl;
    }
    known.clear();
    // At a split of a noncollinear three-point boundary one base fiber is a
    // singleton. Its dilate is a singleton by Fulton. The other fiber has
    // 1, 2, or 3 points. For 2 use the proved M+1 law. For 3 it translates
    // to the entire triangle and its split-sum equality has already been
    // verified at this q in smaller width. Hence each split covers exactly
    // the barycentric supports contained in its base mask.
    for(int q=3;q<=10;q++){
        long long nh=0,ng=0,nb=0;
        for(int w=1;w<=W;w++)for(const auto&t:tris[w]){
            V z=LR(t.l,t.m,t.v,q,0).out;check(t,q,z);
            ng+=atoms(t.covered,q);nh+=z.size();nb++;
        }
        cout<<"q="<<q<<" widths<=5 noncollinear_three="<<nb<<" hives="<<nh
            <<" generators_at_these="<<ng<<" misses=0"<<endl;
    }
}
'''
with TemporaryDirectory(prefix="rank6hb-") as tmp:
    a=Path(tmp)/"scan.cpp"
    a.write_text(src)
    exe=a.with_suffix("")
    subprocess.run([which("c++") or "g++","-std=c++17","-O3",str(a),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True)
```
