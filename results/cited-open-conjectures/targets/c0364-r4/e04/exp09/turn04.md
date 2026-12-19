```python
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
import subprocess, base64, zlib

# Compute the ordinary cone first, without a width cutoff. Intersect its
# lattice with successive boundary-parity conditions to get the q=2 cone.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int D=25, K=56;
using Vec=array<short,K>;
using Form=array<int,D>;
using Mask=uint64_t;
struct H{Vec v{};Mask s=0;int deg=0;};
int k=D;
int idx(int r,int j){return 5+r*(r+1)/2+j;}
int dot(const H&h,const Form&f){int z=0;for(int i=0;i<D;i++)z+=h.v[i]*f[i];return z;}
void term(Form&f,int r,int j,int c){if(r!=5||j!=5)f[idx(r,j)]+=c;}
H add(const H&a,const H&b,int count){
    H c;c.deg=a.deg+b.deg;
    for(int i=0;i<count;i++){int x=a.v[i]+b.v[i];assert(-32768<x&&x<32768);c.v[i]=x;}
    c.s=a.s|b.s;return c;
}
bool dom(const H&a,const H&b,int n){
    if(a.deg>b.deg||(a.s&~b.s))return false;
    for(int i=0;i<n;i++)if(a.v[i]>b.v[i])return false;
    return true;
}
struct Item{int deg,i,j;bool operator<(const Item&o)const{return deg>o.deg;}};
vector<H> cut(vector<H> h,const Form&f){
    bool neg=false;
    for(H&a:h){a.v[k]=dot(a,f);neg|=a.v[k]<0;}
    if(!neg){
        for(H&a:h)if(a.v[k])a.s|=Mask(1)<<k;
        k++;return h;
    }
    priority_queue<Item> heap;
    vector<H> a;
    vector<int> side[3];
    for(int i=0;i<(int)h.size();i++)heap.push({h[i].deg,i,-1});
    while(!heap.empty()){
        Item t=heap.top();heap.pop();
        H x=t.j<0?h[t.i]:add(a[t.i],a[t.j],k+1);
        x.s&=~(Mask(1)<<k);
        int sg=(x.v[k]>0)-(x.v[k]<0);
        bool redundant=false;
        for(int group=0;group<=int(sg!=0);group++){
            for(int i:side[1+(group?sg:0)]){
                if(abs(a[i].v[k])<=abs(x.v[k])&&dom(a[i],x,k)){redundant=true;break;}
            }
            if(redundant)break;
        }
        if(redundant)continue;
        int n=a.size();
        if(sg)for(int j:side[1-sg])heap.push({x.deg+a[j].deg,n,j});
        side[1+sg].push_back(n);a.push_back(x);
    }
    h.clear();for(H&x:a)if(x.v[k]>=0){
        if(x.v[k])x.s|=Mask(1)<<k;
        h.push_back(x);
    }
    k++;return h;
}
vector<Form> L(6),U(6),V(6);
void boundary(){
    for(int r=0;r<6;r++){
        for(int j=r;j<5;j++)L[r][j]=1;
        V[r]=L[r];
        for(int j=0;j<=r;j++)term(V[r],r,j,1);
        for(int i=r;i<6;i++)term(U[r],i,r,1);
    }
}
struct Hash{
    size_t operator()(const Vec&v)const{
        size_t z=0;for(int i=0;i<D;i++)z=z*1000003+v[i];return z;
    }
};
using Set=unordered_set<Vec,Hash>;
struct Cong{Form f;string n;};
vector<Cong> mods(){
    vector<Cong> out;
    for(int i=0;i<5;i++){
        Form g{};g[i]=1;out.push_back({g,"Lgap"+to_string(i+1)});
        out.push_back({U[i],"mu"+to_string(i+1)});
        out.push_back({V[i],"nu"+to_string(i+1)});
    }
    // nu6 parity follows by trace.
    return out;
}
vector<H> restrict_face(vector<H> h,int face){
    // True faces of the same rank-six cone; generators on a face are
    // exactly the members of the ambient Hilbert basis on that face.
    if(!face)return h;
    vector<H> a;
    for(const H&x:h){
        if(dot(x,L[0])!=dot(x,L[1]) || dot(x,U[1])!=dot(x,U[2]) ||
           dot(x,V[3])!=dot(x,V[4]))continue;
        if(face==2 && dot(x,L[3])!=dot(x,L[4]))continue;
        a.push_back(x);
    }
    return a;
}
void parity(vector<H> h,int face){
    auto start=chrono::steady_clock::now();
    auto mods0=mods();
    for(int step=1;!mods0.empty();step++){
        vector<int> odds;
        for(auto&c:mods0){
            int n=0;for(auto&x:h)n+=dot(x,c.f)&1;odds.push_back(n);
        }
        int j=min_element(odds.begin(),odds.end())-odds.begin();
        auto c=mods0[j];int no=odds[j];mods0.erase(mods0.begin()+j);
        if(!no)continue;
        long long pairs=1LL*no*(no+1)/2;
        if(pairs>3500000 || pairs*h.size()>1500000000LL ||
           chrono::duration<double>(chrono::steady_clock::now()-start).count()>38){
            cout<<"STOP face="<<face<<" next="<<c.n<<" input="<<h.size()<<" odd_pairs="<<pairs<<endl;return;
        }
        vector<int> odd,order;vector<H> next;
        Set old,seen;
        for(int i=0;i<(int)h.size();i++){
            old.insert(h[i].v);
            if(dot(h[i],c.f)&1)odd.push_back(i);else next.push_back(h[i]);
            order.push_back(i);
        }
        sort(order.begin(),order.end(),[&](int i,int j){return h[i].deg<h[j].deg;});
        for(int ii=0;ii<no;ii++)for(int jj=0;jj<=ii;jj++){
            H z=add(h[odd[ii]],h[odd[jj]],k);
            if(!seen.insert(z.v).second)continue;
            bool red=false;
            for(int t:order){
                const H&x=h[t];if(x.deg>=z.deg)break;
                if(!dom(x,z,k))continue;
                if(!(dot(x,c.f)&1)){red=true;break;}
                Vec y{};
                for(int s=0;s<k;s++)y[s]=z.v[s]-x.v[s];
                // If the odd remainder is not an old atom its factorization
                // has >=2 terms. With x this yields a proper even subsum.
                if(!old.count(y)){red=true;break;}
            }
            if(!red)next.push_back(z);
        }
        h.swap(next);
        cout<<"lift face="<<face<<" step="<<step<<" "<<c.n<<" odd_pairs="<<pairs<<" basis="<<h.size()<<endl;
    }
    map<int,int> widths;for(auto&x:h){assert(dot(x,V[0])%2==0);widths[dot(x,V[0])/2]++;}
    cout<<"COMPLETE q=2 face="<<face<<" generators="<<h.size()<<" by unscaled width:";
    for(auto t:widths)cout<<" "<<t.first<<":"<<t.second;
    cout<<endl;
    // Replayable basis: raw coordinate bytes sorted lexicographically.
    sort(h.begin(),h.end(),[](auto&a,auto&b){return a.v<b.v;});
    string filename="basis"+to_string(face)+".bin";FILE* fp=fopen(filename.c_str(),"wb");assert(fp);
    for(auto&x:h)for(int i=0;i<D;i++){assert(x.v[i]<256);fputc(x.v[i],fp);}
    fclose(fp);
}
int main(){
    boundary();
    vector<H> h(D);
    for(int i=0;i<D;i++){h[i].v[i]=h[i].deg=1;h[i].s=Mask(1)<<i;}
    for(int r=1;r<6;r++){
        for(int s=r;s>=1;s--){
            if(r==5&&s==5)continue;
            Form f{};
            for(int i=s-1;i<r;i++)term(f,i,s-1,1);
            for(int i=s;i<=r;i++)term(f,i,s,-1);
            h=cut(move(h),f);
        }
        for(int s=0;s<r;s++){
            Form f{};f[r-1]=1;
            for(int j=0;j<s;j++)term(f,r-1,j,1);
            for(int j=0;j<=s;j++)term(f,r,j,-1);
            h=cut(move(h),f);
        }
        cout<<"ordinary after row "<<r+1<<" basis="<<h.size()<<endl;
    }
    map<int,int> hist;for(auto&x:h)hist[dot(x,V[0])]++;
    cout<<"COMPLETE q=1 basis by width:";for(auto kv:hist)cout<<" "<<kv.first<<":"<<kv.second;cout<<endl;
    FILE* fp=fopen("ordinary.bin","wb");assert(fp);
    for(auto&x:h)for(int i=0;i<D;i++){assert(x.v[i]<256);fputc(x.v[i],fp);}fclose(fp);
    for(int face:{2,1,0})parity(restrict_face(h,face),face);
}
'''
with TemporaryDirectory(prefix="hrexact-") as tmp:
    root=Path(tmp)
    (root/"a.cpp").write_text(src)
    subprocess.run([which("c++") or "g++","-O3","-std=c++17","a.cpp","-o","a"],cwd=tmp,check=True)
    subprocess.run([str(root/"a")],cwd=tmp,check=True,timeout=235)
    raw=(root/"ordinary.bin").read_bytes()
    print("Ordinary HB: five lambda gaps then row counts in triangular order, omitting a66.")
    print("zlib/base85:",base64.b85encode(zlib.compress(raw,9)).decode(),flush=True)
    for path in sorted(root.glob("basis*.bin")):
        print("saved in this run:",path.name,len(path.read_bytes())//25)
```
