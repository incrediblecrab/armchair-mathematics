```python
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from math import gcd,lcm
import base64,zlib,struct,hashlib,shutil,tempfile,subprocess

# Standalone producer: no previous temporary files or solver dependencies.
# Use the exact quaternion cap at the eight corners instead of sqrt(3)/N.
# The cone of quaternions making angle <= alpha < pi/2 with the center is
# convex, so checking the eight unnormalized corners covers the whole cube.
SRC=r'''
#include <algorithm>
#include <array>
#include <vector>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <chrono>
using namespace std;
using ll=long long;using Z=__int128_t;
using T=array<int,3>;
struct I{int l,h;};using V=array<I,3>;using B=array<I,5>;
constexpr int E=32768,W=576*64,F=1<<22;
int ma(I x){return max(-x.l,x.h);}
ll sq(ll x){return x*x;}
ll rt(ll x){if(x<=0)return 0;ll u=sqrt((double)x);while(sq(u)>x)--u;while(sq(u+1)<=x)++u;return u;}
ll cr(ll x){return x>0?rt(x-1)+1:0;}
ll fl(ll x,ll d){return x>=0?x/d:-((-x+d-1)/d);}
int dot(T a,T b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
T sub(T a,T b){for(int i=0;i<3;i++)a[i]-=b[i];return a;}
T cross(T a,T b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
T neg(T a){for(int&x:a)x=-x;return a;}
vector<T> vec,gs;
int add(vector<T>&v,T a){int i=find(v.begin(),v.end(),a)-v.begin();if(i==(int)v.size())v.push_back(a);return i;}
using Group=vector<int>;
struct Rule{array<int,6> id;vector<int> g;Group p,m;};
vector<Rule> rules;
void make(Group p,Group m){
    Rule r;r.p=p;r.m=m;r.id.fill(52);
    for(int a:p)for(int b:m)assert(dot(vec[a],vec[b])==1);
    auto test=[&](int side,T a,T b){int i=add(vec,a),j=add(vec,b);r.g.push_back(add(gs,{side,i,j}));};
    for(int s=0;s<2;s++){
        auto &v=s?m:p;if(v.size()>1)for(int j=0;j<(int)v.size();j++)r.id[3*s+j]=26*s+v[j];
        if(v.size()==2){T a=vec[v[0]],b=vec[v[1]];test(s,a,sub(a,b));test(s,b,sub(b,a));}
        if(v.size()==1){auto &opp=s?p:m;T a=vec[opp[0]],b=vec[opp[1]],c=vec[opp[2]];
            int d=dot(a,cross(b,c));assert(d);
            for(T t:{cross(b,c),cross(c,a),cross(a,b)})test(s,vec[v[0]],d>0?t:neg(t));}
    }
    rules.push_back(r);
}
void init(){
    for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)for(int z=-1;z<=1;z++)if(T{x,y,z}>T{})vec.push_back({x,y,z});
    for(int i=0;i<13;i++)vec.push_back(neg(vec[i]));
    for(int i=0;i<13;i++)for(int a=0;a<26;a++)if(dot(vec[i],vec[a])==1)
        for(int b=a+1;b<26;b++)if(dot(vec[i],vec[b])==1)
        for(int c=b+1;c<26;c++)if(dot(vec[i],vec[c])==1&&dot(vec[a],cross(vec[b],vec[c]))){
            make({i},{a,b,c});make({a,b,c},{i});}
    for(int i=0;i<26;i++)for(int j=i+1;j<26;j++){
        int a=(i+13)%26,b=(j+13)%26;if(make_pair(i,j)>make_pair(min(a,b),max(a,b)))continue;
        for(int k=0;k<26;k++)if(dot(vec[i],vec[k])==1&&dot(vec[j],vec[k])==1)
        for(int l=k+1;l<26;l++)if(dot(vec[i],vec[l])==1&&dot(vec[j],vec[l])==1)make({i,j},{k,l});}
    assert(rules.size()==976&&vec.size()<256);
}
pair<ll,ll> mul(ll a,ll b,ll c,ll d){ll i=a*c,j=a*d,k=b*c,l=b*d;return {min({i,j,k,l}),max({i,j,k,l})};}
I quo(ll l,ll h,ll d,ll t){return {int(fl(E*l,l>=0?t:d)),int(-fl(-E*h,h>=0?d:t))};}
V img(B b,int side,T v){
    auto [a,f,c,r,s]=b;auto [n,m,k]=v;ll w2=sq(W);
    auto lin=[](I t,int n){return make_pair(min(ll(t.l)*n,ll(t.h)*n),max(ll(t.l)*n,ll(t.h)*n));};
    if(!side){
        auto [al,ah]=lin(a,m);auto [bl,bh]=lin(f,k);auto [cl,ch]=lin(c,k);
        auto [yl,yh]=mul(W*m+cl,W*m+ch,r.l,r.h);auto [zl,zh]=lin(s,k);
        return {quo(W*n+al+bl,W*n+ah+bh,W,W),quo(yl,yh,w2,w2),quo(zl,zh,W,W)};
    }
    auto [al,ah]=lin(a,n);auto [bl,bh]=lin(f,n);ll l=W*m-ah,h=W*m-al;
    auto [el,eh]=mul(-h,-l,c.l,c.h);
    return {I{E*n,E*n},quo(l,h,r.l,r.h),quo(w2*k-W*bh+el,w2*k-W*bl+eh,ll(W)*s.l,ll(W)*s.h)};
}
struct Lab{int x[3],w[3],err=0,norm,eu;ll d=0;};
struct S{
    B raw,b;Lab lab[26];int axis=0,span=0,mid=0,cut=0;
    vector<int> act;bool ready=false;unique_ptr<S> kids[2];
    S(B t):raw(t),b(t){
        auto &[a,f,c,r,s]=b;ll w2=sq(W),den=w2-sq(c.h);
        for(int it=0;it<4;it++){
            r.l=max<ll>(r.l,rt(w2-sq(a.h)));a.l=max<ll>(a.l,rt(w2-sq(r.h)));
            ll t=sq(s.h)*w2,u=rt(t/den);r.h=min<ll>(r.h,u+(sq(u)*den<t));
            if(r.l>r.h){cut=65016;return;}
            c.l=max<ll>(c.l,rt(w2*(sq(r.l)-sq(s.h))/sq(r.l)));
            s.l=max<ll>(s.l,rt(sq(r.l)*den/w2));
            ll t2=sq(ll(r.h)*c.h);
            s.l=max<ll>(s.l,rt(((w2-sq(ma(f)))*w2-t2)/w2));
            ll bm=rt(((w2-sq(s.h))*w2-t2)/w2);
            if(f.l>=0)f.l=max<ll>(f.l,bm);else if(f.h<=0)f.h=min<ll>(f.h,-bm);
            for(I z:b)if(z.l>z.h){cut=65016;return;}
        }
        if(sq(s.h)*w2<sq(r.l)*den){cut=65016;return;}
        if(6*s.l>=3*W&&sq(6*s.l-3*W)>=8*w2){cut=65017;return;}
        for(int i=0;i<26;i++){
            int side=i/13;T v=vec[i%13];V z=img(b,side,v);Lab &a=lab[i];
            for(int j=0;j<3;j++){I u=z[j];a.x[j]=u.l+u.h;a.w[j]=u.h-u.l;a.err+=ma(u);a.d+=sq(ma(u));}
            if(side){
                ll d=0;for(int e:{b[0].l,b[0].h}){B t=b;t[0]={e,e};V p=img(t,1,v);
                    d=max(d,sq(ma(p[0]))+sq(ma(p[1]))+sq(ma(p[2])));}
                a.d=min(a.d,d);
            }
            if(!side&&a.d<sq(E)){cut=65001+i;return;}
            a.norm=cr(a.d);a.eu=cr(3*a.d);
        }
        for(int j=0;j<5;j++){int t=(j>=3?2:1)*(b[j].h-b[j].l);
            if(t>span){axis=j;span=t;mid=(b[j].l+b[j].h)/2;}}
    }
    void hulls(){
        if(ready)return;ready=true;V v[2][256];
        for(int s=0;s<2;s++)for(int i=0;i<(int)vec.size();i++)v[s][i]=img(b,s,vec[i]);
        vector<bool> ok;
        for(auto [s,i,j]:gs){ll l=0;for(int k=0;k<3;k++){
            I a=v[s][i][k],b=v[s][j][k];l+=mul(a.l,a.h,b.l,b.h).first;}ok.push_back(l>=0);}
        for(int i=0;i<(int)rules.size();i++){bool good=true;for(int g:rules[i].g)good&=ok[g];if(good)act.push_back(i);}
    }
    S& kid(int k){if(!kids[k]){auto t=raw;assert(t[axis].l<mid&&mid<t[axis].h);
        if(k)t[axis].l=mid;else t[axis].h=mid;kids[k]=make_unique<S>(t);}return *kids[k];}
};
struct Q{
    int n;T p;bool bad=false;int d[7][3],ad[7][3],chord=0,cl=F,cu=F;
    unique_ptr<Q> kids[8];
    Q(int n,T p):n(n),p(p){
        int sum=0;for(int i:p){int t=max({0,i,-1-i});sum+=t;if(sq(n+t)>2*sq(n))bad=true;}
        if(sum>n)bad=true;if(bad)return;
        ll w=2*n,x=2*p[0]+1,y=2*p[1]+1,z=2*p[2]+1,h=w*w+x*x+y*y+z*z;
        for(int dx:{-1,1})for(int dy:{-1,1})for(int dz:{-1,1}){
            ll g=h+dx*x+dy*y+dz*z,H=h*(2*g-h+3),del=H-g*g;
            assert(g>0&&del>=0&&2*del<H);
            cl=min<ll>(cl,F-ll((Z(2*F)*del+H-1)/H));
            cu=min<ll>(cu,F-ll(Z(2*F)*del/H));
            chord=max<ll>(chord,cr(ll((Z(4)*F*F*del+H-1)/H)));
        }
        ll M[3][3]={{w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)},
                    {2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)},
                    {2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z}};
        for(int i=0;i<7;i++)for(int j=0;j<3;j++){
            ll v=i>=4?M[i-4][j]:M[0][j]+(i&2?1:-1)*M[1][j]+(i&1?1:-1)*M[2][j];
            d[i][j]=fl(2*E*v+h,2*h);ad[i][j]=abs(d[i][j]);}
    }
    Q& kid(int k){if(!kids[k]){T t;for(int j=0;j<3;j++)t[j]=2*p[j]+((k>>(2-j))&1);
        kids[k]=make_unique<Q>(2*n,t);}return *kids[k];}
};
I proj(const Lab&a,const Q&q,int d){
    ll c=0,e=a.err;for(int j=0;j<3;j++){c+=ll(q.d[d][j])*a.x[j];e+=ll(q.ad[d][j])*a.w[j];}
    return {int((c-e)>>16),int(-((-c-e)>>16))};
}
int length(const Lab&a,const Q&q){
    int u=0;for(int j=0;j<4;j++)u=max(u,ma(proj(a,q,j)));
    // Maximize support over the spherical cap and Euclidean norm ball.
    // If u <= M*cos(theta), the maximum is at initial projection u
    // and angle theta, M=sqrt(3*d); otherwise use M. chord >= sin(theta).
    if(ll(u)*F>ll(a.eu-1)*q.cl)return a.eu;
    ll rem=3*a.d-sq(u);assert(rem>=0);
    return min(a.eu,int((ll(u)*q.cu+cr(rem)*q.chord+F-1)/F));
}
int atom0,minus0,plus0;
int cert(S&s,Q&q){
    int best[2]={100*E,100*E},arg[2]={};
    static int ord[13]={8,0,2,1,3,4,5,6,7,9,10,11,12};
    for(int t=0;t<13;t++){
        for(int side=0;side<2;side++){int j=side?t:ord[t],u=length(s.lab[13*side+j],q);
            if(u<best[side]){best[side]=u;arg[side]=j;}}
        if(ll(best[0])*best[1]<=3*sq(E))return 1+13*arg[0]+arg[1];
    }
    s.hulls();int neg[53],pos[53],atom[53];neg[52]=pos[52]=255;atom[52]=-1;
    constexpr int bit[3]={170,204,240};
    for(int i=0;i<26;i++){
        Lab&a=s.lab[i];int err=(ll(a.norm)*q.chord+F-1)/F,m=255,p=255,c=0,j0=-1;
        for(int k=0;k<3;k++){
            I z=proj(a,q,4+k);z.l-=err;z.h+=err;
            if(z.l<0&&z.h>0){c++;j0=k;continue;}
            if(z.h>0){m&=bit[k];p&=~bit[k];}
            if(z.l<0){m&=~bit[k];p&=bit[k];}
        }
        int j=(i/13)*26+i%13;atom[j]=atom[j+13]=c==0?-1:c==1?3*i+j0:-2;
        if(!c){neg[j]=pos[j]=m;neg[j+13]=pos[j+13]=p;}
        else if(c==1){int h=bit[j0];neg[j]=m&~h;pos[j]=m&h;neg[j+13]=p&h;pos[j+13]=p&~h;}
    }
    int a0[78]={},a1[78]={};
    for(int i:s.act){
        int id=-1,l[2]={255,255},h[2]={255,255};bool bad=false;
        for(int j=0;j<6;j++){int x=rules[i].id[j],k=atom[x];
            if(k==-2||(k>=0&&id>=0&&id!=k)){bad=true;break;}
            if(k>=0)id=k;l[j/3]&=neg[x];h[j/3]&=pos[x];if(!l[j/3]&&!h[j/3]){bad=true;break;}}
        if(bad)continue;
        if(id==-1&&l[0]&&l[1])return 170+i;
        if(id>=0){if(l[0]&&l[1])a0[id]=i+1;if(h[0]&&h[1])a1[id]=i+1;
            if(a0[id]&&a1[id]){atom0=id;minus0=a0[id]-1;plus0=a1[id]-1;return 64000;}}
    }return 0;
}
vector<uint16_t> bytes;ll counts[8]={};int budget,depth,splits,shapeid,open=0,printed=0;
void walk(S&s,Q&q,int dep){
    int id=q.bad?65000:s.cut?s.cut:cert(s,q);
    if(id){bytes.push_back(id);if(id==64000){bytes.push_back(atom0);bytes.push_back(minus0);bytes.push_back(plus0);}
        ++counts[id==65000?0:id==65017?2:id>=65001?1:id==64000?4:id>=170?3:2];return;}
    bool angular=(3LL*W>=ll(q.n)*s.span&&q.n<4096);
    if(dep>=depth||splits>=budget||(!angular&&!(s.raw[s.axis].l<s.mid&&s.mid<s.raw[s.axis].h))){
        ++counts[7];++open;bytes.push_back(0);
        if(printed++<8){cout<<"G "<<shapeid<<" "<<dep<<" "<<splits;for(I z:s.raw)cout<<" "<<z.l<<" "<<z.h;
            cout<<" "<<q.n;for(int i:q.p)cout<<" "<<i;cout<<endl;}return;}
    ++splits;
    if(angular){bytes.push_back(65105);++counts[6];for(int k=0;k<8;k++)walk(s,q.kid(k),dep+1);}
    else{bytes.push_back(65100+s.axis);++counts[5];walk(s.kid(0),q,dep+1);walk(s.kid(1),q,dep+1);}
}
int main(int argc,char**argv){
    assert(argc==7);init();int N=atoi(argv[2]);depth=atoi(argv[3]);budget=atoi(argv[4]);int seconds=atoi(argv[5]);
    assert(N>=4&&N<=64&&!(N&(N-1)));
    FILE*d=fopen(argv[6],"w");assert(d);for(auto&r:rules){for(auto t:{r.p,r.m}){
        fprintf(d,"%zu",t.size());for(int j:t)fprintf(d," %d",j);fputc(' ',d);}fputc('\n',d);}fclose(d);
    FILE*f=fopen(argv[1],"wb");assert(f);auto start=chrono::steady_clock::now();
    vector<unique_ptr<Q>> qs;for(int i=-N/2;i<N/2;i++)for(int j=-N/2;j<N/2;j++)for(int k=-N/2;k<N/2;k++)
        qs.push_back(make_unique<Q>(N,T{i,j,k}));
    vector<int> ends[5]={{0,72,144,216,288},{-288,-216,-144,-72,0,72,144,216,288},
        {0,72,144,216,288},{495,504,540,576,612,648},{432,468,504,540,560}};
    int it=0;while(cin>>shapeid){
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds)break;
        int n=shapeid;B b;for(int j=4;j>=0;j--){int d=ends[j].size()-1,t=n%d;n/=d;b[j]={64*ends[j][t],64*ends[j][t+1]};}
        bytes.clear();S s(b);open=0;for(auto&q:qs){splits=0;walk(s,*q,0);}
        uint32_t h[2]={(uint32_t)shapeid,(uint32_t)bytes.size()};fwrite(h,4,2,f);fwrite(bytes.data(),2,bytes.size(),f);
        if(open)cout<<"U "<<shapeid<<" "<<open<<endl;
        if(++it%4==0)for(auto&q:qs)for(auto&c:q->kids)c.reset();
    }
    assert(!fclose(f));cout<<"COUNTS";for(auto x:counts)cout<<" "<<x;cout<<endl;
}
'''
old=int.from_bytes(zlib.decompress(base64.b85decode("c-s5_pGM#}7S?z2jkEuZg;k8j4!oeg7_1g(gfYYv`~NW3e`HoY+@-(atn$xbAJ`*IDgJL=3;>&;F&F")),"little")
todo=[j for j in range(2560) if not old>>j&1]
assert len(todo)==73
def probe(v):
    a,b,c,r,s=[F(v[i]+v[i+1],2*576*64) for i in range(0,10,2)]
    w=2*v[10];x,y,z=(2*i+1 for i in v[11:])
    R=((w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)),
       (2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)),
       (2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z))
    def dot(a,b):return sum(i*j for i,j in zip(a,b))
    def cross(a,b):return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
    cols=[tuple(F(dot(row,t)) for row in R) for t in ((1,0,0),(a,r,0),(b,r*c,s))]
    scale=lcm(*(x.denominator for col in cols for x in col))
    B=[tuple(int(t*scale) for t in col) for col in cols]
    g=gcd(*(x for col in B for x in col));B=[tuple(x//g for x in col) for col in B]
    C=[cross(B[i-2],B[i-1]) for i in range(3)];D=dot(B[0],C[0])
    def sv(A,U):
        ub=min(sum(map(abs,col)) for col in A)
        bds=[ub*max(map(abs,col))//D for col in U]
        return min((sum(abs(dot(n,r)) for r in zip(*A)),n) for n in
                   product(*(range(-b,b+1) for b in bds)) if n>(0,0,0)),bds
    (p,n),pb=sv(B,C);(q,m),qb=sv(C,B)
    print("Gap probe:",F(p*q,D),B,D,p,q,n,m,pb,qb,flush=True)
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"g.cpp").write_text(SRC)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++20","-march=native",str(p/"g.cpp"),"-o",str(p/"g")],check=True)
    rr=subprocess.run([str(p/"g"),str(p/"f"),"16","38","30000","201",str(p/"rules")],
                      input=" ".join(map(str,todo)),text=True,capture_output=True,check=True,timeout=235)
    print(rr.stdout,flush=True)
    for line in rr.stdout.splitlines():
        if line.startswith("G "): probe(list(map(int,line.split()[4:])));break
    sha=hashlib.sha256();closed=[];partial=[];nodes=0
    with (p/"f").open("rb") as f:
        while h:=f.read(8):
            idx,n=struct.unpack("<II",h);raw=f.read(2*n);assert len(raw)==2*n
            sha.update(h+raw);it=iter(struct.iter_unpack("<H",raw));remaining=16**3;gap=False
            for (code,) in it:
                assert remaining>0;remaining-=1;nodes+=1
                if code==65105:remaining+=8
                elif 65100<=code<65105:remaining+=2
                elif code==64000:
                    atom,lo,hi=[next(it)[0] for _ in range(3)]
                    assert atom<78 and max(lo,hi)<976
                elif code==0:gap=True
                else:assert 1<=code<170+976 or 65000<=code<=65013 or code in (65016,65017)
            assert remaining==0
            (partial if gap else closed).append(idx)
    print("Previously unfinished shape roots: closed",len(closed),"partial",partial,
          "unvisited",sorted(set(todo)-set(closed)-set(partial)),
          "nodes",nodes,"forest SHA256",sha.hexdigest())
    print("Replay producer, C++20, base85(zlib(UTF-8)), SRC SHA256",hashlib.sha256(SRC.encode()).hexdigest(),
          base64.b85encode(zlib.compress(SRC.encode(),9)).decode())
```
