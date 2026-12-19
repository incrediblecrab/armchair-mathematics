```python
import base64, hashlib, shutil, subprocess, tempfile, time, zlib
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <tuple>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using boost::multiprecision::cpp_int;
using U=unsigned _BitInt(256);
using P=vector<U>;
using A=array<int,4>;
using F=array<int,300>;
int n,k;
void ck(bool b,const char*s){if(!b)throw runtime_error(s);}
int sz(A a){return accumulate(a.begin(),a.end(),0);}
int len(A a){return count_if(a.begin(),a.end(),[](int x){return x>0;});}
int col(A a,int j){return count_if(a.begin(),a.end(),[&](int x){return x>=j;});}
bool dom(A a,A b){int d=0;for(int i=0;i<4;i++){d+=a[i]-b[i];if(d<0)return false;}return true;}
int lg(int n){int l=0;for(int i=1;i<n;i*=2)l++;return l;}
int bits(U v){for(int j=3;j>=0;j--){uint64_t w=(uint64_t)(v>>(64*j));if(w)return 64*j+64-__builtin_clzll(w);}return 0;}
int norm(const P& p){U v=0;for(U x:p){if(x>>255)x=-x;if(x>v)v=x;}return bits(v);}
cpp_int big(U x){cpp_int r=0;for(int j=3;j>=0;j--){r<<=64;r+=(uint64_t)(x>>(64*j));}return r;}
string nm(A a){return to_string(a[0])+","+to_string(a[1])+","+to_string(a[2])+","+to_string(a[3]);}
void trim(P& p){while(!p.empty()&&!p.back())p.pop_back();}
void add(P& p,const P& q,int shift=0,int sign=1){
 if(q.empty())return;
 if(p.size()<q.size()+shift)p.resize(q.size()+shift);
 if(sign==1)for(int j=0;j<(int)q.size();j++)p[j+shift]+=q[j];
 else for(int j=0;j<(int)q.size();j++)p[j+shift]-=q[j];
 trim(p);
}
void mul(P& p,int s){
 int m=p.size();if(!m)return;p.resize(m+s);
 for(int j=m-1;j>=0;j--)p[j+s]-=p[j];
}
void divide(P& p,int s){
 if(p.empty())return;
 int m=p.size();ck(m>s,"divisor degree");
 for(int j=s;j<m;j++)p[j]+=p[j-s];
 for(int j=m-s;j<m;j++)ck(p[j]==0,"polynomial remainder");
 p.resize(m-s);
}
void integerfactor(P& p,int e){
 if(e==1||p.empty())return;
 int m=p.size();p.resize(m+e-1);
 U v=0;
 for(int j=m+e-2;j>=0;j--){
   if(j<m)v+=p[j];if(j>=e)v+=p[j-e+1]; // replaced below with backward sliding sum
 }
}
struct Val{P p;int h=0;};
void bracket(Val& v,int e){
 if(e==1||v.p.empty())return;
 ck(v.h+lg(e)<255,"bracket bound");
 int m=v.p.size();P r(m+e-1);
 U z=0;for(int j=0;j<(int)r.size();j++){
   if(j<m)z+=v.p[j];if(j>=e)z-=v.p[j-e];r[j]=z;
 }
 v.p.swap(r);v.h=norm(v.p);
}
F hooks(A a){
 F w{};for(int i=0;i<3;i++)for(int j=1;j<=a[i];j++)w[k*(a[i]-j)+col(a,j)-i]++;
 return w;
}
struct Strip{A b;vector<int> exps;};
struct Weights{vector<Strip> terms;vector<int> common,den;};
map<tuple<A,int,int>,Weights> weightMemo;
vector<int> expand(const F& f){
 vector<int> v;
 for(int i=1;i<300;i++)for(int j=0;j<f[i];j++)v.push_back(i);
 return v;
}
const Weights& weights(A a,int r,int m){
 auto key=make_tuple(a,r,m);auto it=weightMemo.find(key);if(it!=weightMemo.end())return it->second;
 Weights out;vector<pair<A,F>> terms;F den{},ha=hooks(a);
 for(int x=0;x<=min(r,a[0]-a[1]);x++)for(int y=0;y<=min(r-x,a[1]-a[2]);y++){
   int z=r-x-y;if(z>a[2])continue;
   A b{a[0]-x,a[1]-y,a[2]-z,0};if(len(b)>m)continue;
   F hb=hooks(b),w=ha;for(int s=1;s<300;s++)w[s]-=hb[s];w[1]-=r;
   for(int i=0;i<3;i++)if(b[i]!=a[i])for(int j=1;j<=b[i];j++){
     int l=col(b,j)-i-1;if(col(a,j)!=col(b,j))continue;
     int u=k*(b[i]-j)+l,v=k*(a[i]-j)+l;
     w[u+1]++;w[u+k]--;w[v+k]++;w[v+1]--;
   }
   for(int s=1;s<300;s++)den[s]=max(den[s],-w[s]);
   terms.push_back({b,w});
 }
 out.den=expand(den);
 if(!terms.empty()){
   F common=den;
   for(int s=1;s<300;s++){
     int h=terms.front().second[s];for(auto& t:terms)h=min(h,t.second[s]);
     common[s]+=h;
   }
   out.common=expand(common);
   for(auto& [b,w]:terms){
     for(int s=1;s<300;s++)w[s]+=den[s]-common[s];
     auto v=expand(w);ck(v.size()+out.common.size()==out.den.size(),"strip factor count");
     out.terms.push_back({b,move(v)});
   }
 }
 return weightMemo.emplace(key,move(out)).first->second;
}
map<pair<A,A>,Val> smallMemo,largeMemo;
const Val& mon(A a,A u){
 static Val zero,one{{1},1};if(!dom(a,u))return zero;if(a[0]==0)return one;
 int m=len(u);auto key=make_pair(a,u);auto& mem=m<4?smallMemo:largeMemo;
 auto it=mem.find(key);if(it!=mem.end())return it->second;
 Val o;
 if(len(a)==m){
   int s=a[m-1];A b=a,v=u;for(int i=0;i<m;i++){b[i]-=s;v[i]-=s;}
   o=mon(b,v);for(int i=0;i<m;i++)for(int j=1;j<=s;j++)bracket(o,k*(a[i]-j)+col(a,j)-i);
 }else{
   int r=u[m-1];A v=u;v[m-1]=0;
   const Weights& w=weights(a,r,m-1);int mb=0,count=0;
   for(auto& b:w.terms){
     const Val& p=mon(b.b,v);if(p.p.empty())continue;
     mb=max(mb,p.h);count++;
     P z=p.p;for(int e:b.exps)mul(z,e);add(o.p,z);
   }
   for(int e:w.common)mul(o.p,e);
   for(int e:w.den)divide(o.p,e);
   o.h=norm(o.p);
   // The cleared residual is 0 mod 2^256; its integer coefficients are
   // bounded by (1+count)*2^(max input/output bits + denominator count).
   ck(max(mb,o.h)+(int)w.den.size()+lg(1+count)<256,"branch identity bound");
 }
 return mem.emplace(key,move(o)).first->second;
}
int main(int argc,char** argv){
 n=atoi(argv[1]);k=atoi(argv[2]);int start=atoi(argv[3]),stop=atoi(argv[4]);
 vector<A> comps,sources,targets;map<A,int> ix;
 for(int a=0;a<=n;a++)for(int b=0;b<=n-a;b++)for(int c=0;c<=n-a-b;c++){
   A v{a,b,c,n-a-b-c};ix[v]=comps.size();comps.push_back(v);
   if(is_sorted(v.begin(),v.end(),greater<int>())){
     if(len(v)==3)sources.push_back(v);if(len(v)==4)targets.push_back(v);
   }
 }
 vector<int> need(comps.size()),ids(comps.size());iota(ids.begin(),ids.end(),0);
 vector<pair<int,int>> edges[6];vector<int> drop[6];
 for(A b:targets)need[ix.at(b)]=1;
 int h=6;for(int i=2;i>=0;i--)for(int j=3;j>i;j--){
   h--;sort(ids.begin(),ids.end(),[&](int x,int y){return comps[x][j]>comps[y][j];});
   for(int x:ids)if(need[x]&&comps[x][j]){
     A v=comps[x];v[i]++;v[j]--;int p=ix.at(v);
     if(!need[p])drop[h].push_back(p);need[p]=1;edges[h].push_back({x,p});
   }
   reverse(edges[h].begin(),edges[h].end());
 }
 long long pairs=0,pos=0,gaps=0,nonunit=0,badtop=0,baddeg=0;
 stop=min(stop,(int)sources.size());
 for(int si=start;si<stop;si++){
   A a=sources[si];largeMemo.clear();vector<P> f(comps.size());int mb=0;
   for(int x:ids)if(need[x]){
     A u=comps[x];sort(u.begin(),u.end(),greater<int>());
     const Val& v=mon(a,u);mb=max(mb,v.h);f[x]=v.p;
   }
   ck(mb+6*(1+lg(n+1))<255,"extractor bound");largeMemo.clear();
   for(int j=0;j<6;j++){
     auto& es=edges[j];
     for(auto e=es.rbegin();e!=es.rend();e++)add(f[e->first],f[e->second],0,-1);
     for(auto [x,p]:es)add(f[x],f[p],1);
     for(int x:drop[j])P().swap(f[x]);
   }
   for(A b:targets){
     const P& p=f[ix.at(b)];if(!dom(a,b)){ck(p.empty(),"dominance");continue;}
     ck(!p.empty(),"dominated zero");
     int lo=0,hi=p.size()-1,D=0;while(!p[lo])lo++;
     cpp_int at2=0;
     for(int d=hi;d>=lo;d--){
       if(p[d]>>255){cout<<"NEG "<<nm(a)<<" "<<nm(b)<<" "<<k<<" "<<d<<" -"<<big(-p[d])<<endl;return 2;}
       if(p[d])pos++;else gaps++;
       if(n==16){at2<<=1;at2+=big(p[d]);}
     }
     if(n==16)cout<<"V "<<nm(a)<<" "<<nm(b)<<" "<<(at2<<lo)<<"\n";
     for(int i=0;i<4;i++)D+=k*a[i]*(a[i]-1)/2+i*b[i];
     pairs++;nonunit+=(p[lo]!=1);badtop+=(p[hi]!=1);baddeg+=(D!=hi);
     if(si==(int)sources.size()/2 && b==targets.front()){
       int mid=(lo+hi)/2;cout<<"SAMPLE "<<nm(a)<<" "<<nm(b)<<" support "<<lo<<" "<<hi<<" mid "<<mid<<" "<<big(p[mid])<<endl;
     }
   }
   if((si+1)%10==0)cout<<"progress "<<si+1<<"/"<<sources.size()<<" pairs "<<pairs<<" positive "<<pos<<endl;
 }
 cout<<"GRID "<<n<<" "<<k<<" source-range "<<start<<" "<<stop<<"/"<<sources.size()<<" pairs "<<pairs
     <<" positive "<<pos<<" gaps "<<gaps<<" nonunit-low "<<nonunit<<" nonunit-top "<<badtop<<" degree-mismatches "<<baddeg<<endl;
}
'''
src = src[:src.index("void integerfactor")] + src[src.index("struct Val"):]
print("REPLAY",base64.b85encode(zlib.compress(src.encode(),9)).decode(),flush=True)
refs=["c7084884fa72b0aca37ba3329a6ea5c70f260937ff5f28532efd7fe25ca98afa",
      "5931bb99f446ec5f2cf5eaff15dbb33f3e3464af8f9619ed166e0e405fc0aed1",
      "bf2a58b98687f70fddfd39a0bcc89366b664cff485fae99e5431fefb62226a0c"]
clock=time.monotonic()
with tempfile.TemporaryDirectory(dir=".") as tmp:
    wd=Path(tmp).resolve()
    (wd/"g.cpp").write_text(src)
    subprocess.run([shutil.which("clang++") or "clang++","-std=c++17","-O3","-march=native",str(wd/"g.cpp"),"-o",str(wd/"g")],check=True)
    for n,k in [(16,k) for k in (2,3,4)]+[(n,5) for n in range(17,25)]+[(n,k) for n in (27,30) for k in (2,5,9)]:
        left=282-(time.monotonic()-clock)
        if left<2:break
        print("starting",n,k,flush=True)
        try:
            p=subprocess.run([str(wd/"g"),str(n),str(k),"0","1000"],capture_output=True,timeout=left)
            text=p.stdout.decode();err=p.stderr.decode()
        except subprocess.TimeoutExpired as e:
            print((e.stdout or b"").decode().splitlines()[-4:],flush=True);break
        R=[]
        for line in text.splitlines():
            if line.startswith("V "):
                _,a,b,v=line.split()
                part=lambda s:tuple(x for x in map(int,s.split(",")) if x)
                R.append((part(a),part(b),int(v)))
            elif not line.startswith("progress"):print(line,flush=True)
        if p.returncode:
            print("exit",p.returncode,err);break
        if n==16:
            h=hashlib.sha256("".join(f"{a}|{b}|{v}\n" for a,b,v in sorted(R)).encode()).hexdigest()
            print("vertical-Pieri digest",h,"matches",h==refs[k-2],flush=True)
            assert h==refs[k-2] and len(R)==519
        print("cumulative seconds",round(time.monotonic()-clock,1),flush=True)
```
