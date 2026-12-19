```python
import hashlib, subprocess, tempfile, time
from pathlib import Path

src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
using Z=mpz_class;
using A=array<int,4>;
using W=array<short,300>;
int n,k,S;
Z base;
int sizea(A a){return accumulate(a.begin(),a.end(),0);}
int len(A a){return count_if(a.begin(),a.end(),[](int x){return x>0;});}
int col(A a,int j){return count_if(a.begin(),a.end(),[&](int x){return x>=j;});}
bool dom(A a,A b){int d=0;for(int i=0;i<4;i++){d+=a[i]-b[i];if(d<0)return false;}return true;}
int lg(int x){int l=0;for(int j=1;j<x;j*=2)l++;return l;}
void require(bool p,const char* s){if(!p)throw runtime_error(s);}
string name(A a){return to_string(a[0])+","+to_string(a[1])+","+to_string(a[2])+","+to_string(a[3]);}
vector<A> comps,targets,sources;
map<A,int> ix;
vector<int> orig;
vector<pair<int,int>> edges[6];

void plan(){
 for(int i=0;i<=n;i++)for(int j=0;j<=n-i;j++)for(int l=0;l<=n-i-j;l++){
   A a{i,j,l,n-i-j-l};ix[a]=comps.size();comps.push_back(a);
   if(is_sorted(a.begin(),a.end(),greater<int>())){
     if(len(a)==4)targets.push_back(a);
     if(len(a)==3)sources.push_back(a);
   }
 }
 vector<int> need(comps.size()),ids(comps.size());
 iota(ids.begin(),ids.end(),0);for(A a:targets)need[ix.at(a)]=1;
 int h=6;
 for(int i=2;i>=0;i--)for(int j=3;j>i;j--){
   h--;sort(ids.begin(),ids.end(),[&](int x,int y){return comps[x][j]>comps[y][j];});
   for(int x:ids)if(need[x] && comps[x][j]){
     A v=comps[x];v[i]++;v[j]--;int p=ix.at(v);need[p]=1;edges[h].push_back({x,p});
   }
   reverse(edges[h].begin(),edges[h].end());
 }
 for(int x:ids)if(need[x])orig.push_back(x);
}

template<class F> int digits(const Z& v,F f){
 static_assert(GMP_NAIL_BITS==0);
 int step=S/GMP_NUMB_BITS, m=mpz_size(v.get_mpz_t()),carry=0,mb=0;
 const mp_limb_t* p=mpz_limbs_read(v.get_mpz_t());
 Z d;
 for(int off=0,j=0;off<m || carry;off+=step,j++){
   int c=min(step,max(0,m-off));
   if(c)mpz_import(d.get_mpz_t(),c,-1,sizeof(mp_limb_t),0,0,p+off);else d=0;
   d+=carry;carry=(d>=base/2);if(carry)d-=base;
   if(d!=0)mb=max(mb,(int)mpz_sizeinbase(d.get_mpz_t(),2));
   if(v<0)d=-d;
   f(j,d);
 }
 return mb;
}
struct Val{Z v;int bits=0;};
struct Term{A b;Z N;};
struct Weights{Z D;int nf;vector<Term> terms;};
map<pair<A,A>,Val> memo;
map<pair<A,int>,Val> scales;
map<tuple<A,int,int>,Weights> ws;

W hooks(A a){
 W w{};for(int i=0;i<4;i++)for(int j=1;j<=a[i];j++)
   w[k*(a[i]-j)+col(a,j)-i]++;
 return w;
}
const Val& scale(A a,int s){
 auto key=make_pair(a,s);auto it=scales.find(key);if(it!=scales.end())return it->second;
 Z v=1,b=1;
 for(int i=0;i<4;i++)for(int j=1;j<=min(s,a[i]);j++){
   int e=k*(a[i]-j)+col(a,j)-i;
   Z z=((Z(1)<<(S*e))-1)/(base-1);
   v*=z;b*=e;
 }
 int bits=mpz_sizeinbase(b.get_mpz_t(),2);
 require(bits<S-1,"scale guard");
 return scales.emplace(key,Val{move(v),bits}).first->second;
}
Z factors(const W& w){
 Z v=1;for(int s=1;s<(int)w.size();s++)for(int j=0;j<w[s];j++)v=(v<<(S*s))-v;
 return v;
}
const Weights& weights(A a,int r,int m){
 auto key=make_tuple(a,r,m);auto it=ws.find(key);if(it!=ws.end())return it->second;
 vector<pair<A,W>> terms;W den{};W ha=hooks(a);
 for(int x=0;x<=min(r,a[0]-a[1]);x++)for(int y=0;y<=min(r-x,a[1]-a[2]);y++){
   int z=r-x-y;if(z>a[2]-a[3])continue;
   A b{a[0]-x,a[1]-y,a[2]-z,0};if(len(b)>m)continue;
   W hb=hooks(b),w=ha;for(int s=1;s<300;s++)w[s]-=hb[s];
   w[1]-=r;
   for(int i=0;i<3;i++)if(b[i]!=a[i])for(int j=1;j<=b[i];j++){
     int l=col(b,j)-i-1;if(col(a,j)!=col(b,j))continue;
     int u=k*(b[i]-j)+l,v=k*(a[i]-j)+l;
     w[u+1]++;w[u+k]--;w[v+k]++;w[v+1]--;
   }
   for(int s=1;s<300;s++)den[s]=max<int>(den[s],-w[s]);
   terms.push_back({b,w});
 }
 Weights o{factors(den),accumulate(den.begin(),den.end(),0),{}};
 for(auto& [b,w]:terms){
   for(int s=1;s<300;s++)w[s]+=den[s];
   require(accumulate(w.begin(),w.end(),0)==o.nf,"weight degree in factors");
   o.terms.push_back({b,factors(w)});
 }
 return ws.emplace(key,move(o)).first->second;
}

const Val& mon(A a,A u){
 static Val zero{0,0};
 if(!dom(a,u))return zero;
 if(a==u)return scale(a,a[0]);
 auto key=make_pair(a,u);auto it=memo.find(key);if(it!=memo.end())return it->second;
 int m=len(u);Val out;
 if(len(a)==m){
   int s=a[m-1]; A b=a,v=u;
   for(int i=0;i<m;i++){b[i]-=s;v[i]-=s;}
   const Val& p=mon(b,v);const Val& h=scale(a,s);
   out.v=p.v*h.v;out.bits=p.bits+h.bits;
   require(out.bits<S-1,"determinant-shift guard");
 }else{
   int r=u[m-1];A v=u;v[m-1]=0;
   const Weights& w=weights(a,r,m-1);Z num=0;int mb=0;
   for(const auto& term:w.terms){
     const Val& p=mon(term.b,v);mb=max(mb,p.bits);
     mpz_addmul(num.get_mpz_t(),term.N.get_mpz_t(),p.v.get_mpz_t());
   }
   if(w.D==1)out.v=move(num);
   else{
     mpz_divexact(out.v.get_mpz_t(),num.get_mpz_t(),w.D.get_mpz_t());
     require(out.v*w.D==num,"nonexact normalized branching");
   }
   out.bits=digits(out.v,[](int,const Z&){});
   // The cleared polynomial residual vanishes at base. Every coefficient
   // has magnitude < base, since each factor (t^s-1) has 1-norm 2.
   require(max(mb,out.bits)+w.nf+lg(1+w.terms.size())<S,"branch residual guard");
 }
 return memo.emplace(key,move(out)).first->second;
}

int main(int argc,char** argv){
 n=atoi(argv[1]);k=atoi(argv[2]);S=atoi(argv[3]);int start=atoi(argv[4]);
 require(S%GMP_NUMB_BITS==0,"limb alignment");base=Z(1)<<S;plan();
 long long pairs=0,pos=0,gaps=0,nonunitlow=0,topmiss=0,degmiss=0;
 for(int si=start;si<(int)sources.size();si++){
   A a=sources[si];memo.clear();ws.clear();scales.clear();
   vector<Z> f(comps.size());int mb=0;
   for(int id:orig){A u=comps[id];sort(u.begin(),u.end(),greater<int>());
     const Val& p=mon(a,u);f[id]=p.v;mb=max(mb,p.bits);}
   require(mb+6*(1+lg(n+1))<S-1,"extractor guard");
   memo.clear();ws.clear();scales.clear();
   Z tmp;
   for(auto& E:edges){
     for(auto it=E.rbegin();it!=E.rend();it++)f[it->first]-=f[it->second];
     for(auto [x,p]:E){mpz_mul_2exp(tmp.get_mpz_t(),f[p].get_mpz_t(),S);f[x]+=tmp;}
   }
   for(A b:targets){
     const Z& v=f[ix.at(b)];if(!dom(a,b)){require(v==0,"dominance");continue;}
     int lo=-1,hi=-1;long long nz=0;Z low=0,high=0,at2=0;
     int D=0;for(int i=0;i<4;i++)D+=k*a[i]*(a[i]-1)/2+i*b[i];
     digits(v,[&](int j,const Z& d){
       if(!d)return;
       if(lo<0){lo=j;low=d;}hi=j;high=d;nz++;
       if(d<0){cout<<"NEG "<<name(a)<<" "<<name(b)<<" "<<k<<" "<<j<<" "<<d<<endl;exit(2);}
       if(n==16)at2+=d<<j;
     });
     require(lo>=0,"zero dominated coefficient");
     pairs++;pos+=nz;gaps+=hi-lo+1-nz;nonunitlow+=(low!=1);topmiss+=(high!=1);degmiss+=(hi!=D);
     if(n==16)cout<<"V "<<name(a)<<" "<<name(b)<<" "<<at2<<"\n";
     if(si==(int)sources.size()/2 && b==targets.front()){
       int mid=(lo+hi)/2;Z cm=0;digits(v,[&](int j,const Z& d){if(j==mid)cm=d;});
       cout<<"SAMPLE "<<name(a)<<" "<<name(b)<<" support "<<lo<<" "<<hi<<" mid "<<mid<<" "<<cm<<endl;
     }
   }
   if((si+1)%10==0)cout<<"progress "<<si+1<<"/"<<sources.size()<<" pairs "<<pairs<<" positive "<<pos<<endl;
 }
 cout<<"GRID "<<n<<" "<<k<<" sources "<<sources.size()-start<<" pairs "<<pairs
     <<" positive "<<pos<<" gaps "<<gaps<<" nonunit-low "<<nonunitlow
     <<" nonunit-top "<<topmiss<<" degree-mismatches "<<degmiss<<endl;
}
'''
refs = {
    2:"c7084884fa72b0aca37ba3329a6ea5c70f260937ff5f28532efd7fe25ca98afa",
    3:"5931bb99f446ec5f2cf5eaff15dbb33f3e3464af8f9619ed166e0e405fc0aed1",
    4:"bf2a58b98687f70fddfd39a0bcc89366b664cff485fae99e5431fefb62226a0c",
}
clock=time.monotonic()
with tempfile.TemporaryDirectory(dir=".") as tmp:
    wd=Path(tmp).resolve()
    (wd/"grid.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O2",str(wd/"grid.cpp"),"-lgmpxx","-lgmp","-o",str(wd/"grid")],check=True)
    for n,k in [(16,k) for k in refs]+[(n,5) for n in range(17,25)]+[(n,k) for n in (27,30) for k in (2,5,9)]:
        left=282-(time.monotonic()-clock)
        if left<2:break
        print("starting",n,k,flush=True)
        try:
            p=subprocess.run([str(wd/"grid"),str(n),str(k),"384","0"],capture_output=True,timeout=left)
            text=p.stdout.decode(); err=p.stderr.decode()
        except subprocess.TimeoutExpired as e:
            print((e.stdout or b"").decode().splitlines()[-4:],flush=True)
            print("time budget at",n,k);break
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
            print("vertical-Pieri digest",h,"matches",h==refs[k],flush=True)
            assert h==refs[k] and len(R)==519
        print("cumulative seconds",round(time.monotonic()-clock,1),flush=True)
```
