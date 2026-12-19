```python
import base64, os, shutil, subprocess, tempfile, time, zlib
from pathlib import Path

src = r'''
#include <algorithm>
#include <chrono>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using Z=boost::multiprecision::cpp_int;
using L=long long;
using W=__int128_t;
using V=vector<int>;
using Key=pair<int,int>;
using F=map<Key,int>;
template<class T>T add(T a,T b){if constexpr(is_same_v<T,Z>)return a+b;
 else {T c;if(__builtin_add_overflow(a,b,&c))throw overflow_error("add");return c;}}
template<class T>T sub(T a,T b){if constexpr(is_same_v<T,Z>)return a-b;
 else {T c;if(__builtin_sub_overflow(a,b,&c))throw overflow_error("sub");return c;}}
void inc(F& f,Key p,int e){if(!(f[p]+=e))f.erase(p);}
F merge(F f,const F& g,int s=1){for(auto [p,e]:g)inc(f,p,s*e);return f;}
struct P{
 int a=0,b=0,h=0,w=0;vector<L> v;
 P(){} P(int h,int w,int a=0,int b=0):a(a),b(b),h(h),w(w),v(h*w){}
 L& at(int i,int j){return v[i*w+j];}
 L at(int i,int j)const{return v[i*w+j];}
 void trim(){int u=h,l=w,d=-1,r=-1;
 for(int i=0;i<h;i++)for(int j=0;j<w;j++)if(at(i,j)){u=min(u,i);d=max(d,i);r=max(r,j);l=min(l,j);}
 if(d<0){*this=P();return;} if(!u&&!l&&d+1==h&&r+1==w)return;
 P g(d-u+1,r-l+1,a+u,b+l);for(int i=0;i<g.h;i++)copy_n(&at(i+u,l),g.w,&g.at(i,0));*this=move(g);}
};
P unit(int a=0,int b=0){P g(1,1,a,b);g.v[0]=1;return g;}
void append(P& f,const P& g,int s){if(!g.h)return;
 if(!f.h){f=g;if(s<0)for(auto& x:f.v)x=sub(0LL,x);return;}
 int a=min(f.a,g.a),b=min(f.b,g.b),h=max(f.a+f.h,g.a+g.h)-a,w=max(f.b+f.w,g.b+g.w)-b;
 if(a!=f.a||b!=f.b||h!=f.h||w!=f.w){P t(h,w,a,b);
 for(int i=0;i<f.h;i++)copy_n(&f.at(i,0),f.w,&t.at(i+f.a-a,f.b-b));f=move(t);}
 for(int i=0;i<g.h;i++)for(int j=0;j<g.w;j++){auto& x=f.at(i+g.a-a,j+g.b-b);x=s>0?add(x,g.at(i,j)):sub(x,g.at(i,j));}}
void mul(P& f,Key p){if(!f.h)return;auto [a,b]=p;P g(f.h+a,f.w+b,f.a,f.b);
 for(int i=0;i<f.h;i++)copy_n(&f.at(i,0),f.w,&g.at(i,0));
 for(int i=0;i<f.h;i++)for(int j=0;j<f.w;j++){auto& x=g.at(i+a,j+b);x=sub(x,f.at(i,j));}f=move(g);}
bool divide(P& f,Key p){if(!f.h)return true;auto [a,b]=p;int h=f.h-a,w=f.w-b;if(h<=0||w<=0)return false;
 P z=f,g(h,w,f.a,f.b);for(int i=0;i<z.h;i++)for(int j=0;j<z.w;j++){L x=z.at(i,j);if(!x)continue;
 if(i>=h||j>=w)return false;g.at(i,j)=x;auto& y=z.at(i+a,j+b);y=add(y,x);}f=move(g);return true;}
void applyf(P& p,const F& f){for(auto [k,e]:f)for(int j=0;j<e;j++)mul(p,k);
 for(auto [k,e]:f)for(int j=0;j< -e;j++)if(!divide(p,k))throw logic_error("inexact factor");}

struct Shape{V x;int n=0,id=0,rowarm=0;F c,b;vector<vector<pair<int,F>>> down;
 int parent=0,strip=0;F first;vector<pair<int,F>> others;};
vector<Shape> ss;map<V,int> idx;vector<V> by(19);
void gen(int n,int cap,V& x){if(!n){Shape s;s.x=x;s.id=ss.size();
 for(int i=0;i<(int)x.size();i++){s.n+=x[i];s.rowarm+=x[i]*(x[i]-1)/2;
 for(int j=1;j<=x[i];j++){int l=0;for(int u=i+1;u<(int)x.size();u++)l+=x[u]>=j;inc(s.c,{x[i]-j,l+1},1);}
 int m=1;for(int u=i-1;u>=0&&x[u]==x[i];u--)m++;inc(s.b,{0,m},1);}
 s.down.resize(x.size()+1);by[s.n].push_back(s.id);idx[x]=s.id;ss.push_back(s);return;}
 for(int j=min(cap,n);j>=1;j--){x.push_back(j);gen(n-j,j,x);x.pop_back();}}
void downward(Shape& s,int i,int r,V& z,F f){if(i==(int)s.x.size()){
 if(r)s.down[r].push_back({idx.at(z),f});return;}
 int v=s.x[i],m=1;while(i+m<(int)s.x.size()&&s.x[i+m]==v)m++;
 int keep=z.size();for(int d=0;d<=m;d++){z.resize(keep);z.insert(z.end(),m-d,v);
 if(v>1)z.insert(z.end(),d,v-1);F g=f;for(int j=1;j<=d;j++){inc(g,{0,m-d+j},1);inc(g,{0,j},-1);}
 downward(s,i+m,r+d,z,g);}z.resize(keep);}
void init(){V t;for(int n=0;n<=18;n++)gen(n,n,t);
 vector<vector<V>> up(ss.size(),vector<V>(19));
 for(auto& s:ss){downward(s,0,0,t,F());for(int r=1;r<(int)s.down.size();r++)for(auto& e:s.down[r])up[e.first][r].push_back(s.id);}
 for(auto& s:ss)if(s.n){V a=s.x;int r=count(a.begin(),a.end(),a[0]);for(int i=0;i<r;i++)a[i]--;
 while(a.size()&&!a.back())a.pop_back();int A=idx.at(a);s.parent=A;s.strip=r;s.first=merge(s.c,ss[A].c,-1);
 for(int v:up[A][r])if(v!=s.id){const V& z=ss[v].x;F f=merge(s.c,ss[v].c,-1);V cols;
 for(int i=0;i<(int)z.size();i++)if(i>=(int)a.size()||z[i]!=a[i])cols.push_back(z[i]);
 sort(cols.begin(),cols.end());cols.erase(unique(cols.begin(),cols.end()),cols.end());
 for(int i=0;i<(int)a.size();i++)if(a[i]==z[i])for(int j:cols)if(j<=a[i]){
 int l=0,m=0;for(int u=i+1;u<(int)a.size();u++)l+=a[u]>=j;
 for(int u=i+1;u<(int)z.size();u++)m+=z[u]>=j;
 int h=a[i]-j;inc(f,{h,m+1},1);inc(f,{h+1,m},-1);inc(f,{h,l+1},-1);inc(f,{h+1,l},1);}
 s.others.push_back({v,f});}}}
bool dom(int x,int y){const auto& a=ss[x].x;const auto& b=ss[y].x;if(a.size()>b.size())return false;
 int d=0;for(int i=0;i<(int)a.size();i++){d+=a[i]-b[i];if(d<0)return false;}return true;}
int minuscol(V a){for(auto& j:a)j--;while(a.size()&&!a.back())a.pop_back();return idx.at(a);}
int category(int x,int y){auto a=ss[x].x,b=ss[y].x;if(!dom(x,y))return 0;if(a.size()==b.size())return 1;
 int d=0;for(int i=0;i<(int)a.size();i++){d+=a[i]-b[i];if(d==0)return 2;}
 if(a[0]*(int)b.size()<36){int w=a[0];a.resize(b.size());reverse(a.begin(),a.end());for(auto& j:a)j=w-j;
 while(a.size()&&!a.back())a.pop_back();F rat=merge(ss[x].c,ss[idx.at(a)].c,-1);bool ok=true;
 for(auto [p,e]:rat)if(e<0&&p!=Key{0,1})ok=false;if(ok)return 3;}
 return b[0]==1?4:5;}
struct Term{const P* p;F f;int sign;};
unordered_map<int,P> memo;V top;size_t bytes=0;
const P& D(int x,int y){int key=x*ss.size()+y;auto it=memo.find(key);if(it!=memo.end())return it->second;
 auto& s=ss[x];auto& u=ss[y];P g;
 if(x==y){g=unit();applyf(g,merge(s.c,s.b,-1));}
 else if(u.x[0]==1)g=unit(s.rowarm);
 else if(s.x.size()==u.x.size()){int a=minuscol(s.x),b=minuscol(u.x);g=D(a,b);
 applyf(g,merge(merge(s.c,ss[a].c,-1),merge(ss[b].b,u.b,-1)));}
 else {vector<Term> terms;int r=s.strip;
 if(r<(int)u.down.size())for(auto& [b,hl]:u.down[r])if(dom(s.parent,b)){
 F f=merge(merge(s.first,hl),merge(ss[b].b,u.b,-1));terms.push_back({&D(s.parent,b),f,1});}
 for(auto& [z,f]:s.others)if(dom(z,y))terms.push_back({&D(z,y),f,-1});
 F den;for(auto& t:terms)for(auto [k,e]:t.f)if(e<0)den[k]=max(den[k],-e);
 for(auto& t:terms){P f=*t.p;applyf(f,merge(den,t.f));append(g,f,t.sign);}
 g.trim();applyf(g,merge(F(),den,-1));}
 if(s.n==18)top.push_back(key);bytes+=g.v.size()*8+80;return memo.emplace(key,move(g)).first->second;}
struct Stats{L tested=0,finite=0,bands=0,gaps=0,restored=0,miss=0,msum=0,fact=0;} st;
struct Ans{int type=0,k=0,d=0;Z val=0;};
template<class T>vector<T> evaluate(const P& p,int m,int k){int A=p.h-1,B=p.w-1;vector<T> z(k*A+B+1);
 for(int i=0;i<=A;i++)for(int j=0;j<=B;j++){auto& v=z[k*i+j];v=add<T>(v,T(p.at(i,j)));}
 for(int j=0;j<m;j++){for(int d=1;d<(int)z.size();d++)z[d]=add<T>(z[d],z[d-1]);
 if(z.back()!=0)throw logic_error("nonpolynomial specialization");}return z;}
template<class T>Ans check(const P& p,int m){int A=p.h-1,B=p.w-1,h=max(1,m);
 if(!m&&all_of(p.v.begin(),p.v.end(),[](L x){return x>=0;}))return {};
 vector<vector<T>> S(B+3+h);
 for(int k=1;k<=B+2+h;k++){auto v=evaluate<T>(p,m,k);for(int d=0;d<(int)v.size();d++)if(v[d]<0)return {1,k,d+p.a*k+p.b,Z(v[d])};
 if(k>=B+1)S[k]=move(v);}
 vector<T> row(h),g(h*h);
 for(int i=0;i<=A;i++)for(int s=0;s<=B;s++){for(int j=0;j<h;j++){int k=B+3+j;row[j]=S[k][k*i+s];}
 for(int a=0;a<h;a++){if(row[0]<0)return {2};for(int j=0;j<h-a-1;j++)row[j]=sub<T>(row[j+1],row[j]);}}
 for(int i=0;i<A;i++){for(int v=0;v<h;v++)for(int u=0;u<h-v;u++){
 int k=B+1+u+v;g[v*h+u]=S[k][k*i+B+u];}
 for(int b=0;b<h;b++){copy_n(g.begin(),h-b,row.begin());
 for(int a=0;a<h-b;a++){if(row[0]<0)return {3};for(int j=0;j<h-b-a-1;j++)row[j]=sub<T>(row[j+1],row[j]);}
 for(int v=0;v<h-b-1;v++)for(int u=0;u<h-b-v-1;u++)g[v*h+u]=sub<T>(g[(v+1)*h+u],g[v*h+u]);}}
 st.finite+=B+2;st.bands+=(A+1)*(B+1);st.gaps+=A;return {};}
Ans cert(const P& p,int m){try{return check<W>(p,m);}catch(const overflow_error&){return check<Z>(p,m);}}
string shape(int i){string s="(";for(int j:ss[i].x)s+=to_string(j)+",";return s+")";}
void test(int x,int y,bool detail=false){const P& p=D(x,y);if(!p.h)throw logic_error("zero dominated");
 int m=18-ss[y].x.size(),orig=m;P f=p;
 // Peel only exact factors (1-q^a t^b)/(1-t)=[ka+b]_t, preserving a sufficient test.
 vector<Key> cand;for(auto [k,e]:ss[x].c)cand.push_back(k);
 for(int a=1;a<=ss[x].x[0];a++)cand.push_back({a,0});
 for(int b=1;b<=(int)ss[y].x.size();b++)cand.push_back({0,b});
 sort(cand.begin(),cand.end(),[](Key u,Key v){return make_tuple(u.first+u.second,u.first,u.second)>make_tuple(v.first+v.second,v.first,v.second);});
 cand.erase(unique(cand.begin(),cand.end()),cand.end());
 for(Key k:cand)while(m&&divide(f,k))m--;
 Ans ans=cert(f,m);if(ans.type&&m!=orig)ans=cert(p,orig);
 if(ans.type){P full=p;F fac=ss[y].b;inc(fac,{0,1},-(int)ss[y].x.size());applyf(full,fac);
 ans=cert(full,orig);st.restored++;}
 if(ans.type){cout<<"UNRESOLVED "<<shape(x)<<" "<<shape(y)<<" type/k/d/value "<<ans.type<<" "<<ans.k<<" "<<ans.d<<" "<<ans.val<<endl;st.miss++;}
 st.tested++;st.fact+=orig-m;st.msum+=m;
 if(detail){cout<<"FOCUS D q/t ranges "<<p.a<<":"<<p.a+p.h-1<<" "<<p.b<<":"<<p.b+p.w-1
 <<" nnz "<<count_if(p.v.begin(),p.v.end(),[](L v){return v!=0;})<<" peeled "<<orig-m<<" residual m "<<m
 <<" residual dimensions "<<f.h<<"x"<<f.w<<" status "<<ans.type<<endl;
 P full=p;applyf(full,ss[y].b);auto z=evaluate<Z>(full,18,2);Z sum=0;for(auto& v:z)sum+=v;
 cout<<"FOCUS actual k=2 sum "<<sum<<endl;}}
void clear_top(){for(int key:top){bytes-=memo.at(key).v.size()*8+80;memo.erase(key);}top.clear();
 if(bytes>125000000){memo.clear();bytes=0;}}
int main(int argc,char**argv){init();int lo=stoi(argv[1]),hi=stoi(argv[2]),secs=stoi(argv[3]);
 L counts[6]={};for(int y:by[18])for(int x:by[18])counts[category(x,y)]++;
 cout<<"classes";for(auto c:counts)cout<<" "<<c;cout<<endl;
 test(idx.at({9,6,3}),idx.at({6,6,3,3}),true);st=Stats();clear_top();
 auto t=chrono::steady_clock::now();int j=lo;
 for(;j<hi;j++){int y=by[18].at(j);for(int x:by[18])if(category(x,y)==5)test(x,y);
 clear_top();if((j+1)%40==0)cout<<"progress "<<j+1<<" tested "<<st.tested<<endl;
 if(chrono::duration<double>(chrono::steady_clock::now()-t).count()>secs){j++;break;}}
 cout<<"RANGE ["<<lo<<","<<j<<") tested finite bands gaps restored unresolved peeled residual_m "<<st.tested<<" "<<st.finite
 <<" "<<st.bands<<" "<<st.gaps<<" "<<st.restored<<" "<<st.miss<<" "<<st.fact<<" "<<st.msum<<endl;}
'''
packed=base64.b85encode(zlib.compress(src.encode(),9)).decode()
with tempfile.TemporaryDirectory(prefix="mac18_") as tmp:
    path=Path(tmp)
    (path/"p.cpp").write_text(src)
    try:
        comp=subprocess.run([shutil.which("g++") or "c++","-O2","-std=c++17",str(path/"p.cpp"),"-o",str(path/"p")],capture_output=True,text=True,timeout=45)
        if comp.returncode: print(comp.stderr[:3500],flush=True)
        else:
            run=subprocess.run([str(path/"p"),"0","385","215"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=236)
            print(run.stdout,flush=True)
            print("native exit",run.returncode,flush=True)
        if comp.returncode or run.returncode or "RANGE [0,385)" not in run.stdout:
            print("portable source",packed,flush=True)
    except (OSError,subprocess.TimeoutExpired) as e:
        print("execution",repr(e),"portable source",packed,flush=True)
```
